/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.ModelFrobenius
public import Nyll.EtaleCohomology.Frobenius.ProperWeights
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyRootsExact
import Nyll.EtaleCohomology.Classical.AdicIsomorphism
import Nyll.EtaleCohomology.Lefschetz.Components
import Nyll.EtaleCohomology.Lefschetz.DisjointCover
import Nyll.EtaleCohomology.Lefschetz.JointPullback
import Nyll.EtaleCohomology.Lefschetz.ProperComponents

/-!
# Detecting Frobenius roots on connected components

Use the comparison isomorphism of the given Cartesian square. A finite
partition of the model over the ground field induces a disjoint cover of
the geometric scheme preserved by Frobenius. Characteristic roots can be
tested on this cover, even if a piece splits over the algebraic closure.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius
open Stacks.EtaleCohomology EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

-- Pullback is contravariant, both for the comparison isomorphism and
-- for the inclusions of the members of a partition.
private theorem pullback_intertwines {X Y : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime] (m : ℕ)
    (a : Y ⟶ X) (F : X ⟶ X) (G : Y ⟶ Y) (w : G ≫ a = a ≫ F) :
    ∀ x, rationalEllAdicCohomologyPullback ℓ a m (rationalEllAdicCohomologyPullback ℓ F m x) =
      rationalEllAdicCohomologyPullback ℓ G m (rationalEllAdicCohomologyPullback ℓ a m x) :=
  LinearMap.congr_fun ((rationalEllAdicCohomologyPullback_comp a F ℓ m).symm.trans
    ((congrArg (fun g : Y ⟶ X => rationalEllAdicCohomologyPullback ℓ g m) w.symm).trans
      (rationalEllAdicCohomologyPullback_comp G a ℓ m)))

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {X X₀ : Scheme.{u}} {e : X ⟶ X₀} {c : X ⟶ Spec (.of K)} {f : X₀ ⟶ Spec (.of k)}
    [IsProper f] (sq : IsPullback e c f (specAlgebraMap k K))
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    {ℓ : ℕ} [Fact ℓ.Prime] (m : ℕ) (σ : ℚ_[ℓ] →+* ℂ)

-- Work with the comparison as an arbitrary equivariant isomorphism.
-- Neither the topology on the model nor its chosen pullback is needed here.
private theorem isRoot_of_equivariant_iso {A B : Scheme.{u}} (a : B ≅ A)
    (F : A ⟶ A) (G : B ⟶ B) (w : G ≫ a.hom = a.hom ≫ F)
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ A m)]
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ B m)] {z : ℂ}
    (hz : ((rationalEllAdicCohomologyPullback ℓ F m).charpoly.map σ).IsRoot z) :
    ((rationalEllAdicCohomologyPullback ℓ G m).charpoly.map σ).IsRoot z :=
  isRoot_charpoly_map_of_injective σ (j := rationalEllAdicCohomologyPullback ℓ a.hom m)
    (pullback_intertwines (ℓ := ℓ) m a.hom F G w)
    (rationalEllAdicCohomologyIso ℓ a m).injective hz

private theorem isRoot_geometricFrobeniusBaseChange (z : ℂ)
    (hz : letI : IsAlgClosed K := IsAlgClosure.isAlgClosed k
          letI : IsProper c := MorphismProperty.of_isPullback sq inferInstance
          letI := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ c m
          let H := rationalEllAdicCohomologyPullback ℓ (modelFrobenius sq p q hcard) m
          (H.charpoly.map σ).IsRoot z) :
    letI := finiteDimensional_geometricCohomology K ℓ f m
    let G := rationalEllAdicCohomologyPullback ℓ
      (geometricFrobeniusBaseChange (Over.mk f) K p q hcard) m
    (G.charpoly.map σ).IsRoot z := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : IsProper c := MorphismProperty.of_isPullback sq inferInstance
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ c m
  have := finiteDimensional_geometricCohomology K ℓ f m
  exact isRoot_of_equivariant_iso m σ (B := fieldBaseChange (Over.mk f) K)
    sq.isoPullback.symm (modelFrobenius sq p q hcard)
    (geometricFrobeniusBaseChange (Over.mk f) K p q hcard)
    (geometricFrobeniusBaseChange_comp_modelIso sq p q hcard) hz

-- Work with any Cartesian lifts of the clopen pieces. Only the last
-- step, after the root has been located, uses the chosen base change.
private theorem exists_isRoot_on_cartesian_pieces {ι : Type u} [Finite ι]
    {Y Y₀ : ι → Scheme.{u}} (j : ∀ i, Y₀ i ⟶ X₀)
    [∀ i, IsOpenImmersion (j i)] [∀ i, IsClosedImmersion (j i)]
    (a : ∀ i, Y i ⟶ X) (b : ∀ i, Y i ⟶ Y₀ i)
    (s : ∀ i, IsPullback (a i) (b i) e (j i))
    (tag : X → ι) (ha : ∀ i (x : X), x ∈ Set.range (a i).base ↔ tag x = i)
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X m)] (z : ℂ)
    (hz : let H := rationalEllAdicCohomologyPullback ℓ (modelFrobenius sq p q hcard) m
          (H.charpoly.map σ).IsRoot z) :
    ∃ i,
      letI := finiteDimensional_geometricCohomology K ℓ (j i ≫ f) m
      let G := rationalEllAdicCohomologyPullback ℓ
        (geometricFrobeniusBaseChange (Over.mk (j i ≫ f)) K p q hcard) m
      (G.charpoly.map σ).IsRoot z := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have su (i) : IsPullback (b i) (a i ≫ c) (j i ≫ f) (specAlgebraMap k K) :=
    ((s i).paste_horiz sq.flip).flip
  have : ∀ i, IsOpenImmersion (a i) := fun i =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (s i).flip inferInstance
  have : ∀ i, IsProper (a i ≫ c) := fun i =>
    MorphismProperty.of_isPullback (su i) inferInstance
  have hdim (i) := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ (a i ≫ c) m
  have hc (x : X) : ∃ i, x ∈ Set.range (a i).base := ⟨tag x, (ha _ x).mpr rfl⟩
  have hd (i j) (h : i ≠ j) : Disjoint (Set.range (a i).base) (Set.range (a j).base) := by
    refine Set.disjoint_left.mpr fun x hx hy => h ?_
    exact ((ha i x).mp hx).symm.trans ((ha j x).mp hy)
  let H := rationalEllAdicCohomologyPullback ℓ (modelFrobenius sq p q hcard) m
  let G (i) := rationalEllAdicCohomologyPullback ℓ (modelFrobenius (su i) p q hcard) m
  let r (i) := rationalEllAdicCohomologyPullback ℓ (a i) m
  have he (i) : ∀ y, r i (H y) = G i (r i y) :=
    pullback_intertwines (ℓ := ℓ) m (a i) _ _
      (modelFrobenius_naturality sq p q hcard (su i) (a i) (j i) (s i).w rfl)
  have hj := injective_rational_pullback_disjoint_cover a hc hd ℓ m
  obtain ⟨i, hr⟩ := exists_isRoot_of_injective_pi σ H G r hj he hz
  exact ⟨i, isRoot_geometricFrobeniusBaseChange (su i) p q hcard m σ z hr⟩

/-- A characteristic root on a proper scheme over a finite field occurs
on the standard geometric base change of a connected open and closed
subscheme over the same finite field. -/
theorem exists_connected_component_of_isRoot (z : ℂ)
    (hz : letI : IsAlgClosed K := IsAlgClosure.isAlgClosed k
          letI : IsProper c := MorphismProperty.of_isPullback sq inferInstance
          letI := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ c m
          let H := rationalEllAdicCohomologyPullback ℓ (modelFrobenius sq p q hcard) m
          (H.charpoly.map σ).IsRoot z) :
    ∃ (U : X₀.Opens) (_ : IsClosedImmersion U.ι),
      ConnectedSpace U.toScheme ∧
        letI := finiteDimensional_geometricCohomology K ℓ (U.ι ≫ f) m
        let G := rationalEllAdicCohomologyPullback ℓ
          (geometricFrobeniusBaseChange (Over.mk (U.ι ≫ f)) K p q hcard) m
        (G.charpoly.map σ).IsRoot z := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : IsProper c := MorphismProperty.of_isPullback sq inferInstance
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ c m
  have := noetherian_of_proper_over_field f
  have := finite_connectedComponents_of_noetherian X₀
  obtain ⟨U, hu, hi, hr⟩ := exists_connected_clopen_pieces X₀
  have ha (i) (x : X) :
      x ∈ Set.range (pullback.fst e (U i).ι).base ↔ ConnectedComponents.mk (e x) = i := by
    rewrite [IsOpenImmersion.range_pullbackFst]
    exact hr i (e x)
  obtain ⟨i, hz'⟩ := exists_isRoot_on_cartesian_pieces sq p q hcard m σ
    (ι := _root_.ConnectedComponents X₀) (Y := fun i => pullback e (U i).ι)
    (Y₀ := fun i => (U i).toScheme)
    (fun i => (U i).ι) (fun i => pullback.fst e (U i).ι) (fun i => pullback.snd e (U i).ι)
    (fun i => IsPullback.of_hasPullback e (U i).ι) (fun x => ConnectedComponents.mk (e x))
    ha z hz
  exact ⟨U i, hi i, hu i, hz'⟩

end EtaleCohomology.Lefschetz
