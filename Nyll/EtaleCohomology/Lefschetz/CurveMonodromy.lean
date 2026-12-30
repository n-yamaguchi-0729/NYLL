/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibreBaseChange
public import Nyll.EtaleCohomology.Lefschetz.FamilyInvariants
public import Nyll.EtaleCohomology.Lefschetz.PureMonodromy
import Nyll.EtaleCohomology.Families.GeometricPullback
import Nyll.EtaleCohomology.Lefschetz.ClosedPurity
import Nyll.EtaleCohomology.Duality.ClosedFiniteness
import Nyll.EtaleCohomology.Duality.OpenFiniteness

/-!
# Geometric semisimplicity for a smooth proper family

Work with a Cartesian model of the base and of the family. The marked
fibre serves both as the arithmetic fibre and as the geometric fibre.
Transport along a fibre functor isomorphism accounts for the choice of
base point in the arithmetic fundamental group.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Representation
open EtaleCohomology.Classical EtaleCohomology.Families EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

private theorem intertwines_composite {E G H J V W : Type*}
    [Field E] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [Group J] [TopologicalSpace J] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (ρ : Representation E G V) (σ : Representation E J W) (L : W ≃ₗ[E] V)
    (a : H →ₜ* G) (b : J →ₜ* H)
    (h : ∀ γ v, L (σ γ v) = ρ (a (b γ)) (L v)) :
    ∀ γ v, L (σ γ v) = ρ ((a.toMonoidHom.comp b.toMonoidHom) γ) (L v) :=
  fun γ v => h γ v

variable {k K : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Algebra k K] [IsAlgClosure k K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    (B : BigEtaleSite.{u}) {Y Z : B.Scheme}
    [IsAffine Y.obj] [ConnectedSpace Y.obj] [ConnectedSpace Z.obj]
    (f : Y.obj ⟶ Spec (.of k)) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (a : Y.obj ⟶ Spec (.of (Polynomial k))) [IsOpenImmersion a]
    (ha : a ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = f)
    (d : Z ⟶ Y) (p : Z.obj ⟶ Spec (.of K))
    (sx : IsPullback d.hom p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {X X' T : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (g' : X' ⟶ Z.obj) [IsProper g'] [Smooth g'] (r : X' ⟶ X)
    (sr : IsPullback r g' g d.hom)
    (hΩ : B.Contains (Spec (.of K))) (b : Spec (.of K) ⟶ Z.obj)
    (w : GeometricPoint (Spec (.of K))) (h : T ⟶ Spec (.of K)) [IsProper h] [Smooth h]
    (e : T ⟶ X') (sq : IsPullback e h g' b) (i : ℕ)

include ha sx sr in
/-- Geometric semisimplicity for a smooth proper family over an open of
the affine line over a finite field, and the corresponding fixed-vector
criterion for the dual action. Purity is obtained on each closed fibre. -/
theorem semisimple_monodromy_affineLine
    (hκ : ∀ c : Y.obj, B.Contains (Spec (.of (Y.obj.residueField c)))) :
    let σ := familyMonodromy hℓ B Z hΩ b w p g' h e sq i
    IsSemisimpleRepresentation σ ∧
      Disjoint σ.dual.invariants (Coinvariants.ker σ.dual) := by
  have hk : IsUnit (ℓ : k) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hℓ.ne_zero (by rw [← map_natCast (algebraMap k K), hz, map_zero])
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian Y.obj := ⟨⟩
  have : ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    sx.isoPullback.hom.surjective.connectedSpace sx.isoPullback.hom.continuous
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ h i
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace Y.obj
    (w.map (b ≫ d.hom)) ((w.map b).map d.hom)
  let hl' := isUnit_global_prime hℓ (g' ≫ p)
  have hc := continuousCoefficients_rationalMonodromy B Y hΩ (b ≫ d.hom) w g h (e ≫ r)
    (sq.paste_horiz sr) (isUnit_global_prime hk (g ≫ f)) i
    (finite_finiteLevelCohomology_of_smooth hℓ h 0 i)
  obtain ⟨L, hL⟩ := rationalMonodromy_restriction B d g g' r sr hΩ (b ≫ d.hom) w h (e ≫ r)
    (sq.paste_horiz sr) hΩ b w h e sq t (isUnit_global_prime hk (g ≫ f)) hl' i
  have hi := geometric_range_eq_ker_of_isPullback k K d.hom p f sx (w.map b) (w.map (b ≫ d.hom)) t
  have hp (ι : ℚ_[ℓ] →+* ℂ) (y : closedPoints Y.obj) :=
    constant_norm_closed_frobenius hk B Y f g hΩ (b ≫ d.hom) w h (e ≫ r)
      (sq.paste_horiz sr) i ι y (hκ y.val)
  have ht := intertwines_composite
    (rationalMonodromy B Y hΩ (b ≫ d.hom) w g h (e ≫ r) (sq.paste_horiz sr)
      (isUnit_global_prime hk (g ≫ f)) i)
    (rationalMonodromy B Z hΩ b w g' h e sq hl' i) L
    (etaleFundamentalGroupBasePointHom t) (etaleFundamentalGroupMap d.hom (w.map b)) hL
  have hss := isSemisimple_geometric_of_pure_curve B Y ℓ f a ha K hk (w.map (b ≫ d.hom))
    (rationalMonodromy B Y hΩ (b ≫ d.hom) w g h (e ≫ r) (sq.paste_horiz sr)
      (isUnit_global_prime hk (g ≫ f)) i) hc hp _ hi
    (rationalMonodromy B Z hΩ b w g' h e sq hl' i) L ht
  exact ⟨hss, disjoint_dual_coinvariants_of_semisimple _ hss⟩

end EtaleCohomology.Lefschetz
