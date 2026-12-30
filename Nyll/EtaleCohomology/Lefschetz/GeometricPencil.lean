/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FrobeniusTrace
public import Nyll.EtaleCohomology.Lefschetz.ModelWeights
public import Nyll.EtaleCohomology.Lefschetz.PencilBoundary
public import Nyll.EtaleCohomology.Lefschetz.PencilGraph
import Nyll.EtaleCohomology.Frobenius.ComplexEmbedding
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The image on a geometric fibre of a Lefschetz pencil

Use a finite field of definition for the ambient variety, an ample
bundle, the marked fibre and the closed complement of the graph.
The graph itself over the parameter curve need not be part of the
descent data. Frobenius commutes with both restrictions to the open
of the fibre by the universal property of the pullback.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Stacks.Frobenius
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {ℓ : ℕ} [Fact ℓ.Prime] {X Y V X₀ Y₀ Z₀ : Scheme.{u}} [IsIntegral X]

/-- Over the algebraic closure of a finite field, the invariant image
for the smooth family descends to the ambient variety. The singular
closed complement need not be connected or of pure dimension. -/
theorem range_pullback_eq_invariants_of_geometric_pencil
    (hℓ : IsUnit (ℓ : K)) (c : X ⟶ Spec (.of K)) [IsProper c]
    (m : ℕ) [SmoothOfRelativeDimension (m + 1) c]
    (j : Y ⟶ X) {Z : Set X} (F : SmoothPencil c j Z)
    (v : V ⟶ Y) (a : V ⟶ F.W) (ha : v ≫ F.e = a ≫ F.v)
    (haxis : LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))
    {Γ : Type*} [Group Γ]
    (ρ : Representation ℚ_[ℓ] Γ (rationalEllAdicCohomology ℓ Y m))
    (hedge : LinearMap.range (rationalEllAdicCohomologyPullback ℓ F.e m) = ρ.invariants)
    (x : X ⟶ X₀) (f : X₀ ⟶ Spec (.of k)) [IsProper f]
    (sx : IsPullback x c f (specAlgebraMap k K)) {L : X₀.Modules} (hL : IsInvertible L)
    (hA : @IsAmple X _ (hL.pullback x).stacksLine)
    (y : Y ⟶ Y₀) (g : Y₀ ⟶ Spec (.of k)) [IsProper g] [Smooth g]
    (sy : IsPullback y (j ≫ c) g (specAlgebraMap k K))
    (j₀ : Y₀ ⟶ X₀) (hj : j ≫ x = y ≫ j₀)
    (i₀ : Z₀ ⟶ X₀) [IsClosedImmersion i₀]
    (hc : Set.range (F.v ≫ F.i).base = (x.base ⁻¹' Set.range i₀.base)ᶜ) :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have := Fintype.ofFinite k
  obtain ⟨r, hp, hcard⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have hne : ℓ ≠ ringChar k := by
    intro h
    apply hℓ.ne_zero
    rw [h, ← map_natCast (algebraMap k K), (ringChar.spec k _).2 (dvd_refl _), map_zero]
  obtain ⟨σ⟩ := nonempty_padic_complex_embedding ℓ
  have := F.open_ambient
  let U := (F.v ≫ F.i).opensRange
  have hu : Set.range U.ι.base = Set.range (F.v ≫ F.i).base := Scheme.Opens.range_ι U
  obtain ⟨e, he, hv⟩ := exists_pencil_graph_factor F U hu
  have hker := (ker_graph_pullback_le F U hu (ℓ := ℓ) v a ha m).trans haxis
  let i := pullback.fst x i₀
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst x i₀))
  have hi : Set.range U.ι.base = (Set.range i.base)ᶜ := by
    rw [hu, hc]
    exact congrArg (fun T : Set X => Tᶜ) (Scheme.Pullback.range_fst x i₀).symm
  have sz : IsPullback (pullback.snd x i₀) (i ≫ c) (i₀ ≫ f) (specAlgebraMap k K) :=
    ((IsPullback.of_hasPullback x i₀).paste_horiz sx.flip).flip
  have : IsProper (j ≫ c) := MorphismProperty.of_isPullback sy inferInstance
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ (j ≫ c) m
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ (i ≫ c) (m + 1)
  let φX := modelFrobenius sx (ringChar k) r hcard
  let φY := modelFrobenius sy (ringChar k) r hcard
  let φZ := modelFrobenius sz (ringChar k) r hcard
  have hjφ : φY ≫ j = j ≫ φX := modelFrobenius_naturality sx (ringChar k) r hcard sy j j₀ hj rfl
  have hiφ : φZ ≫ i = i ≫ φX :=
    modelFrobenius_naturality sx (ringChar k) r hcard sz i i₀ pullback.condition rfl
  obtain ⟨φU, huφ⟩ := exists_modelFrobenius_open sx (ringChar k) r hcard U
    (Set.range i₀.base)ᶜ (hu.trans hc)
  let φV := pullback.map j U.ι j U.ι φY φU φX hjφ.symm huφ.symm
  have hq : 1 < ringChar k ^ (r : ℕ) := by rw [← hcard]; exact Fintype.one_lt_card
  refine range_pullback_eq_invariants_of_boundary hℓ c m j F.e F.i F.member U e he
    _ _ hv i hi ρ hedge hker hq (σ := σ) φX φU φZ φY φV huφ hiφ
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) ?_ ?_ ?_
  · exact frobenius_pullback_top hℓ c hL x φX (modelFrobenius_comp_base sx _ _ hcard)
      (ringChar k) (isInCharacteristic_of_over (Over.mk f)) r
      (modelFrobenius_comp_model sx _ _ hcard) (m + 1) hA
  · exact (proper_modelFrobenius_weights sy (ringChar k) r hcard hne m σ).2 inferInstance
  · simpa only [Nat.cast_add, Nat.cast_one] using
      (proper_modelFrobenius_weights sz (ringChar k) r hcard hne (m + 1) σ).1

end EtaleCohomology.Lefschetz
