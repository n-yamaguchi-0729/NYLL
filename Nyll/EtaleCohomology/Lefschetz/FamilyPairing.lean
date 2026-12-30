/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FamilyInvariants
public import Nyll.EtaleCohomology.Duality.RationalPoincare
public import Nyll.EtaleCohomology.Lefschetz.FixedFunctionals
import Nyll.EtaleCohomology.Lefschetz.InvariantCup
import Nyll.EtaleCohomology.Families.MonodromyCup

/-!
# The intersection form on the invariant part of a smooth proper family

On an affine curve each invariant class extends to the total space.
If the top degree extends too, the action fixes the values of the
pairing with that class. This is enough to use coinvariants of the dual.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Representation
open Stacks.EtaleCohomology EtaleCohomology.Classical EtaleCohomology.Families
open EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X T : Scheme.{u}}
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (hΩ : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of k))) (p : Y.obj ⟶ Spec (.of k))
    (g : X ⟶ Y.obj) [IsProper g] [Smooth g] (h : T ⟶ Spec (.of k)) (e : T ⟶ X)
    (sq : IsPullback e h g b)

private theorem scalarExtension_apply_of_eq {G : Type*} [Group G] (n : ℕ)
    (ρ : Representation ℤ_[ℓ] G (ellAdicCohomology T ℓ n))
    (τ : Representation ℚ_[ℓ] G (rationalEllAdicCohomology ℓ T n))
    (hτ : τ = scalarExtension ℚ_[ℓ] ρ) (σ : G) (u : rationalEllAdicCohomology ℓ T n) :
    τ σ u = scalarExtension ℚ_[ℓ] ρ σ u := by
  subst τ
  rfl

private theorem familyMonodromy_apply (n : ℕ) (σ : EtaleFundamentalGroup Y.obj (y.map b))
    (u : rationalEllAdicCohomology ℓ T n) :
    familyMonodromy hℓ B Y hΩ b y p g h e sq n σ u =
      scalarExtension ℚ_[ℓ] (integralMonodromy
        (finiteMonodromy B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p)) n)
        (finiteMonodromy_reduction B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p)) n))
          σ u :=
  scalarExtension_apply_of_eq (T := T) (ℓ := ℓ) n
    (integralMonodromy
      (finiteMonodromy B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p)) n)
      (finiteMonodromy_reduction B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p)) n))
    (familyMonodromy hℓ B Y hΩ b y p g h e sq n) rfl σ u

private theorem familyMonodromy_cup_add {i j : ℕ}
    (σ : EtaleFundamentalGroup Y.obj (y.map b)) (z : rationalEllAdicCohomology ℓ T i)
    (x : rationalEllAdicCohomology ℓ X j) :
    familyMonodromy hℓ B Y hΩ b y p g h e sq (i + j) σ
        (rationalEllAdicCup T ℓ i j (i + j) rfl z (rationalEllAdicCohomologyPullback ℓ e j x)) =
      rationalEllAdicCup T ℓ i j (i + j) rfl (familyMonodromy hℓ B Y hΩ b y p g h e sq i σ z)
        (rationalEllAdicCohomologyPullback ℓ e j x) := by
  have hc := finiteMonodromy_cup B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p))
    (i := i) (j := j)
  have hr := rationalMonodromy_cup (ℓ := ℓ) (P := X) (Y := T)
    (G := EtaleFundamentalGroup Y.obj (y.map b))
    (finiteMonodromy B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p)))
    (finiteMonodromy_reduction B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p))) e
    (i := i) (j := j) (k := i + j) rfl hc σ z x
  refine (familyMonodromy_apply hℓ B Y hΩ b y p g h e sq (i + j) σ _).trans ?_
  refine hr.trans ?_
  exact congrArg (fun w : rationalEllAdicCohomology ℓ T i =>
    rationalEllAdicCup T ℓ i j (i + j) rfl w (rationalEllAdicCohomologyPullback ℓ e j x))
    (familyMonodromy_apply hℓ B Y hΩ b y p g h e sq i σ z).symm

/-- Monodromy commutes with right cup by a class on the total space. -/
theorem familyMonodromy_cup {i j d : ℕ} (hij : i + j = d)
    (σ : EtaleFundamentalGroup Y.obj (y.map b)) (z : rationalEllAdicCohomology ℓ T i)
    (x : rationalEllAdicCohomology ℓ X j) :
    familyMonodromy hℓ B Y hΩ b y p g h e sq d σ
        (rationalEllAdicCup T ℓ i j d hij z (rationalEllAdicCohomologyPullback ℓ e j x)) =
      rationalEllAdicCup T ℓ i j d hij (familyMonodromy hℓ B Y hΩ b y p g h e sq i σ z)
        (rationalEllAdicCohomologyPullback ℓ e j x) := by
  let P (n : ℕ) (hn : i + j = n) : Prop :=
    familyMonodromy hℓ B Y hΩ b y p g h e sq n σ
        (rationalEllAdicCup T ℓ i j n hn z (rationalEllAdicCohomologyPullback ℓ e j x)) =
      rationalEllAdicCup T ℓ i j n hn (familyMonodromy hℓ B Y hΩ b y p g h e sq i σ z)
        (rationalEllAdicCohomologyPullback ℓ e j x)
  have h₀ := familyMonodromy_cup_add hℓ B Y hΩ b y p g h e sq (i := i) (j := j) σ z x
  exact Eq.rec (motive := P) h₀ hij

variable [IsAffine Y.obj] [Smooth p] (hd : topologicalKrullDim Y.obj ≤ (1 : ℕ))
    [ConnectedSpace T] [IsProper h] (m : ℕ) [SmoothOfRelativeDimension m h]
    (hs : Function.Surjective (rationalEllAdicCohomologyPullback ℓ e (2 * m)))

include hd hs in
/-- In the presence of a global generating top class, pairing against
a fixed middle class produces an invariant functional. -/
theorem familyMonodromy_cup_fixed
    (x : rationalEllAdicCohomology ℓ T m)
    (hx : x ∈ (familyMonodromy hℓ B Y hΩ b y p g h e sq m).invariants)
    (σ : EtaleFundamentalGroup Y.obj (y.map b)) (z : rationalEllAdicCohomology ℓ T m) :
    rationalEllAdicCup T ℓ m m (2 * m) (by omega)
        (familyMonodromy hℓ B Y hΩ b y p g h e sq m σ z) x =
      rationalEllAdicCup T ℓ m m (2 * m) (by omega) z x := by
  have he (i : ℕ) := range_fibre_eq_invariants hℓ B Y hΩ b y p g h e sq i hd m
  rw [← he] at hx
  obtain ⟨w, rfl⟩ := hx
  rw [← familyMonodromy_cup hℓ B Y hΩ b y p g h e sq]
  have ht (v : rationalEllAdicCohomology ℓ T (2 * m)) :
      v ∈ (familyMonodromy hℓ B Y hΩ b y p g h e sq (2 * m)).invariants :=
    (he (2 * m)) ▸ (show v ∈ LinearMap.range
      (rationalEllAdicCohomologyPullback ℓ e (2 * m)) from hs v)
  exact ht _ σ

include hd hs in
/-- Injectivity into dual coinvariants implies nondegeneracy of the
intersection form on the full invariant subspace. -/
theorem nondegenerate_family_invariants
    (t : rationalEllAdicCohomology ℓ T (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (ht : Function.Injective t)
    (hi : let ρ := familyMonodromy hℓ B Y hΩ b y p g h e sq m
          Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual)) :
    (LinearMap.BilinForm.restrict (tracePairing T ℓ t (a := m) (b := m) (by omega)).flip
      (familyMonodromy hℓ B Y hΩ b y p g h e sq m).invariants).Nondegenerate := by
  have := finiteDimensional_rationalEllAdicCohomology_of_smooth_proper hℓ h m m
  have hm : m + m = 2 * m := by omega
  have hp := (isPerfPair_tracePairing_of_smooth_proper hℓ h m t ht hm).flip
  exact nondegenerate_restrict_of_dual_coinvariants _ _ hp.nondegenerate.1
    (fun x hx σ z => congrArg t
      (familyMonodromy_cup_fixed hℓ B Y hΩ b y p g h e sq hd m hs x hx σ z)) hi

end EtaleCohomology.Lefschetz
