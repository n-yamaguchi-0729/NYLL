/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.CurveBlocks
public import Nyll.EtaleCohomology.Frobenius.BlockCoordinates
public import Nyll.EtaleCohomology.Frobenius.HomWeights

/-!
# The fixed part of a pointwise pure representation on a curve

First handle arithmetic fixed vectors in weight zero. For arbitrary
weight and geometric fixed vectors, use the inclusion of the kernel in
the original space, viewed as an arithmetic fixed vector in a Hom space.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Representation
open scoped Matrix

namespace EtaleCohomology

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X.obj]
    [ConnectedSpace X.obj] {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [IsAffine X.obj] (e : X.obj ⟶ Spec (.of (Polynomial k))) [IsOpenImmersion e]
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = f)
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)
    (hℓ : ℓ ≠ p) (x : GeometricPoint X.obj) (ι : ℚ_[ℓ] →+* ℂ)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (EtaleFundamentalGroup X.obj x) V)
    (hρ : ContinuousCoefficients ρ)

include he j kbar hcard hℓ hρ

/-- Arithmetic fixed vectors in a pointwise weight-zero representation
inject into the coinvariants for the kernel of the map to the Galois group. -/
theorem disjoint_arithmetic_invariants_of_norm_eq_one
    (hp : ∀ (y : closedPoints X.obj) (z : ℂ),
      ((ρ (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    Disjoint ρ.invariants
      (Coinvariants.ker (ρ.comp (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype)) := by
  let D := ρ.invariants
  have hd (g) : D ≤ D.comap (ρ g) := by
    intro v hv
    change ρ g v ∈ D
    rwa [show ρ g v = v from hv g]
  let b := (Module.finBasis ℚ_[ℓ] D).equivFun
  let d := (Module.finBasis ℚ_[ℓ] (V ⧸ D)).equivFun
  have hs := sumSplitting (R := ℤ_[ℓ]) (Module.finrank ℚ_[ℓ] D) (Module.finrank ℚ_[ℓ] (V ⧸ D))
  have hs' := hs.map (PadicInt.Coe.ringHom (p := ℓ))
  obtain ⟨t, ht⟩ := exists_equiv_of_block_splitting D hs' b d
  have hi := matrixAction_constant_block D hs' ρ t d ht le_rfl
  have hq := matrixAction_quotient_block D ρ hd t d ht
  have hγ := continuous_matrixAction (ρ.quotient D hd) d (hρ.quotient D hd)
  have hT := continuous_matrixAction ρ t hρ
  have hdis := disjoint_of_pure_curve_blocks B X ℓ f e he j kbar p n hcard hℓ x ι hs hT hγ hi hq
    (fun y z hz => by
      rw [matrixAction_charpoly] at hz
      exact hp y z (isRoot_charpoly_map_of_surjective ι (p := D.mkQ)
        (fun _ => rfl) D.mkQ_surjective hz))
  refine Submodule.disjoint_def.mpr fun v hv hk => ?_
  have hm := matrixAction_mem_ker ρ t (etaleFundamentalGroupMap f x).toMonoidHom.ker hk
  apply t.injective
  rw [map_zero]
  refine Submodule.disjoint_def.mp hdis (t v) ?_ hm
  apply (hs'.exact _).mp
  refine (ht v).trans ?_
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D).mpr hv, map_zero]

/-- The geometric fixed part injects into the geometric coinvariants.
Only the common absolute value at each point is used, so the statement
also applies to the contragredient representation. -/
theorem disjoint_geometric_invariants_of_pure
    (hp : ∀ y : closedPoints X.obj, ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ,
      ((ρ (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z → ‖z‖ = c) :
    let S := (etaleFundamentalGroupMap f x).toMonoidHom.ker
    Disjoint (invariants (ρ.comp S.subtype)) (Coinvariants.ker (ρ.comp S.subtype)) := by
  let S := (etaleFundamentalGroupMap f x).toMonoidHom.ker
  by_contra hn
  obtain ⟨D, hd, hnz, hi, hk⟩ := exists_fixed_inclusion_of_not_disjoint ρ S hn
  let T := linHom (ρ.subrepresentation D hd) ρ
  have hT : ContinuousCoefficients T := hρ.linHom (hρ.subrepresentation D hd)
  have hu (y : closedPoints X.obj) (z : ℂ)
      (hz : ((T (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z) : ‖z‖ = 1 := by
    obtain ⟨_, hc, hy⟩ := hp y
    exact norm_eq_one_linHom_subrepresentation ι ρ D hd _ hc hy z hz
  have hdis := disjoint_arithmetic_invariants_of_norm_eq_one B X ℓ f e he j kbar p n hcard hℓ
    x ι T hT hu
  exact hnz (Submodule.disjoint_def.mp hdis _ hi hk)

end EtaleCohomology
