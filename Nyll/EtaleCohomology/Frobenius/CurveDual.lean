/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.CurveInjectivity
public import Nyll.EtaleCohomology.Frobenius.DualCoefficients
import Nyll.EtaleCohomology.Frobenius.ComplexEmbedding
import
  StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-!
# The geometric fixed part on the dual of a pure family

Choose a compactification and an embedding of the coefficient field,
then pass the conclusion from the arithmetic action to the geometric
group acting on the chosen fibre.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Representation

namespace EtaleCohomology

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X.obj]
    [ConnectedSpace X.obj] {k : Type u} [Field k] [Finite k] (f : X.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [IsAffine X.obj] (e : X.obj ⟶ Spec (.of (Polynomial k))) [IsOpenImmersion e]
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = f)
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (hℓ : IsUnit (ℓ : k)) (x : GeometricPoint X.obj)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (EtaleFundamentalGroup X.obj x) V)

include he kbar hℓ

/-- Fixed vectors inject into coinvariants over the geometric subgroup of a
pointwise pure system on an open subset of the affine line. -/
theorem disjoint_invariants_of_pure_curve
    (hρ : ContinuousCoefficients ρ)
    (hp : ∀ (ι : ℚ_[ℓ] →+* ℂ) (y : closedPoints X.obj), ∃ c : ℝ, 0 < c ∧
      ∀ z : ℂ, ((ρ (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z → ‖z‖ = c) :
    let S := (etaleFundamentalGroupMap f x).toMonoidHom.ker
    Disjoint (invariants (ρ.comp S.subtype)) (Coinvariants.ker (ρ.comp S.subtype)) := by
  have := Fintype.ofFinite k
  obtain ⟨n, hp', hcard⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp'⟩
  have hne : ℓ ≠ ringChar k := fun h =>
    hℓ.ne_zero (by rw [h]; exact (ringChar.spec k _).2 (dvd_refl _))
  obtain ⟨j⟩ : Nonempty (CompactificationOf (Over.mk f)) := IsCofiltered.nonempty
  obtain ⟨ι⟩ := nonempty_padic_complex_embedding ℓ
  exact disjoint_geometric_invariants_of_pure B X ℓ f e he j kbar (ringChar k) n hcard hne
    x ι ρ hρ (hp ι)

/-- A pointwise pure arithmetic action supplies the injectivity criterion
for invariant functionals on any realization of the geometric action. -/
theorem disjoint_dual_invariants_of_pure_curve
    (hρ : ContinuousCoefficients ρ)
    (hp : ∀ (ι : ℚ_[ℓ] →+* ℂ) (y : closedPoints X.obj), ∃ c : ℝ, 0 < c ∧
      ∀ z : ℂ, ((ρ (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z → ‖z‖ = c)
    {Γ W : Type*} [Group Γ] [AddCommGroup W] [Module ℚ_[ℓ] W]
    (i : Γ →* EtaleFundamentalGroup X.obj x)
    (hi : i.range = (etaleFundamentalGroupMap f x).toMonoidHom.ker)
    (σ : Representation ℚ_[ℓ] Γ W) (l : W ≃ₗ[ℚ_[ℓ]] V)
    (hl : ∀ g w, l (σ g w) = ρ (i g) (l w)) :
    Disjoint σ.dual.invariants (Coinvariants.ker σ.dual) := by
  refine disjoint_dual_invariants_of_range ρ _ i hi σ l hl ?_
  refine disjoint_invariants_of_pure_curve B X ℓ f e he kbar hℓ x ρ.dual
    (ContinuousCoefficients.dual ρ hρ) ?_
  intro ι y
  obtain ⟨c, hc, h⟩ := hp ι y
  exact ⟨c⁻¹, inv_pos.mpr hc, norm_eq_inv_of_dual ρ ι _ h⟩

end EtaleCohomology
