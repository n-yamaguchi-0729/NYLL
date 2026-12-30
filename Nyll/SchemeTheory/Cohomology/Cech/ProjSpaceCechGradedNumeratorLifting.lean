/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModulePresentationFiniteH
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModulePresentationKerIsFG
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedPresentationShift
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedSerreVanishing
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedGlobalSections
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedFreeGlobalSections
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.Linarith

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Lifting global Čech sections to homogeneous numerators

The degree pieces of a finitely generated graded module are finite over
the coefficient ring, by the actual homogeneous presentation. Over a
Noetherian ring, every sufficiently positive global Čech section lifts
to a numerator in its homogeneous degree. Serre vanishing kills the
connecting class in the first cohomology of the presentation kernel;
the remaining lift through the free source is a polynomial numerator.

Both the section and its numerator are constructed from the original
presentation. No uniform regularity or eventual surjectivity is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjSpaceCech.GradedModule

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Every homogeneous degree piece of a finitely generated graded module
is finite over the coefficient ring. -/
theorem finite_grade (D : GradedModule R n) (hD : IsFG D) (e : ℤ) :
    Module.Finite R (D.grade e) := by
  obtain ⟨σ⟩ := hD
  have hfree : (σ.F.grade e).FG := by
    change (Submodule.pi Set.univ (fun k : σ.J => freeGrade R n (e + σ.d₀ k))).FG
    apply Submodule.fg_pi
    intro k
    by_cases hk : 0 ≤ e + σ.d₀ k
    · rw [freeGrade_of_nonneg R n hk]
      exact MvPolynomial.homogeneousSubmodule_fg (Fin (n + 1)) R (e + σ.d₀ k).toNat
    · rw [freeGrade, ite_eq_right hk]
      exact Submodule.fg_bot
  have himage : (σ.F.grade e).map σ.hom.toLinearMap = D.grade e := by
    apply le_antisymm
    · rintro m ⟨a, ha, rfl⟩
      exact σ.hom.mem_grade e a ha
    · intro m hm
      obtain ⟨a, ha, ham⟩ := σ.surj e m hm
      exact ⟨a, ha, ham⟩
  apply Module.Finite.of_fg
  rw [← himage]
  exact hfree.map σ.hom.toLinearMap

private theorem augmentation_surjective_of_H_one {D : GradedModule R n}
    (σ : Presentation D) (hK : Subsingleton (H σ.ker 1))
    (hF : Function.Surjective (augmentation σ.F)) :
    Function.Surjective (augmentation D) := by
  intro z
  have hz : z ∈ LinearMap.ker (σ.connectingHom 0) := LinearMap.mem_ker.mpr (hK.elim _ _)
  obtain ⟨w, hw⟩ := σ.ker_connectingHom_le_range 0 hz
  obtain ⟨m, rfl⟩ := hF w
  exact ⟨σ.hom.gradeMap 0 m, (augmentation_naturality σ.hom m).symm.trans hw⟩

/-- The outer shift acts first on the test degree. -/
theorem shift_shift (D : GradedModule R n) (a b : ℤ) :
    (D.shift a).shift b = D.shift (b + a) := by
  unfold GradedModule.shift
  congr 1
  funext i
  exact congrArg D.grade (add_assoc i b a)

private theorem shift_free_family {ι : Type} [Fintype ι] (e : ι → ℤ) (d : ℤ) :
    (pi (fun k => FD R n (e k))).shift d = pi (fun k => FD R n (d + e k)) :=
  congrArg (fun F : ι → GradedModule R n => pi F)
    (funext fun k => shift_shift (free R n) (e k) d)

private theorem free_eventually (R : Type u) [CommRing R] (n : ℕ)
    {ι : Type} [Fintype ι] (e : ι → ℤ) :
    Filter.Eventually (fun d => Function.Surjective
      (augmentation ((pi (fun k => FD R n (e k))).shift d))) Filter.atTop := by
  have pos : Filter.Eventually (fun d => ∀ k, -e k ≤ d) Filter.atTop :=
    Filter.eventually_all.mpr fun k => Filter.eventually_atTop.mpr ⟨-e k, fun _ h => h⟩
  refine pos.mono fun d hd => ?_
  rw [shift_free_family]
  refine augmentation_pi_surjective _ fun k => augmentation_FD_surjective (R := R) (n := n) (d +
    e k) ?_
  have bound := hd k
  linarith

private theorem shift_source {D : GradedModule R n} (σ : Presentation D) (d : ℤ) :
    (σ.shift d).F = σ.F.shift d :=
  (shift_free_family (R := R) (n := n) σ.d₀ d).symm

private theorem lift_shift {D : GradedModule R n} (σ : Presentation D) (d : ℤ)
    (hK : Subsingleton (H (σ.ker.shift d) 1))
    (hF : Function.Surjective (augmentation (σ.F.shift d))) :
    Function.Surjective (augmentation (D.shift d)) := by
  apply augmentation_surjective_of_H_one (σ.shift d)
  · rwa [Presentation.shift_ker]
  · rwa [shift_source]

/-- Past a common bound the two lifting obstructions vanish. -/
theorem exists_twist_bound_surjective_augmentation [IsNoetherianRing R]
    (D : GradedModule R n) (hD : IsFG D) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e → Function.Surjective (augmentation (D.shift e)) := by
  obtain ⟨σ⟩ := hD
  have ker : Filter.Eventually (fun d => Subsingleton (H (σ.ker.shift d) 1)) Filter.atTop :=
    Filter.eventually_atTop.mpr
      (exists_twist_bound_subsingleton_H_succ σ.ker (Presentation.ker_isFG σ) 0)
  exact Filter.eventually_atTop.mp ((ker.and (free_eventually R n σ.d₀)).mono
    fun d h => lift_shift σ d h.1 h.2)

/-- A common denominator-one representative on all the charts of a global section. -/
abbrev HasNumerator (D : GradedModule R n) (d : ℤ) (c : H (D.shift d) 0) : Prop :=
  ∃ m : D.M, m ∈ D.grade d ∧
    ∃ hm : m ∈ (D.shift d).grade (∑ j : Fin (n + 1), ((0 : Fin (n + 1) → ℕ) j : ℤ)),
      ∀ s : Idx n 0, c.val s = sec.mk (D.shift d) (Idx.img n s) ⟨0, fun _ _ => rfl, m, hm⟩

theorem hasNumerator_iff (D : GradedModule R n) (d : ℤ) (c : H (D.shift d) 0) :
    HasNumerator D d c ↔ c ∈ LinearMap.range (augmentation (D.shift d)) := by
  have grade : (D.shift d).grade 0 = D.grade d := congrArg D.grade (zero_add d)
  have weight : (∑ j : Fin (n + 1), ((0 : Fin (n + 1) → ℕ) j : ℤ)) = 0 := by
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero]
  constructor
  · rintro ⟨m, hm, _, h⟩
    exact ⟨⟨m, by rw [grade]; exact hm⟩, Subtype.ext (funext fun s => (h s).symm)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m.val, by rw [← grade]; exact m.property, by rw [weight]; exact m.property,
      fun _ => rfl⟩

theorem exists_forall_H_zero_shift_eq_sec_mk_of_isFG [IsNoetherianRing R]
    (D : GradedModule R n) (hD : IsFG D) :
    ∃ b : ℤ, ∀ d : ℤ, b ≤ d → ∀ c, HasNumerator D d c := by
  obtain ⟨b, hb⟩ := exists_twist_bound_surjective_augmentation D hD
  exact ⟨b, fun d hd c => (hasNumerator_iff D d c).mpr (hb d hd c)⟩

theorem Presentation.forall_H_zero_shift_eq_sec_mk_of_subsingleton_H_one
    {D : GradedModule R n} (σ : Presentation D) (d : ℤ)
    (hK : Subsingleton (H (σ.ker.shift d) 1)) (hF : ∀ c, HasNumerator σ.F d c) :
    ∀ c, HasNumerator D d c := fun c =>
  (hasNumerator_iff D d c).mpr
    (lift_shift σ d hK (fun z => (hasNumerator_iff σ.F d z).mp (hF z)) c)

theorem exists_forall_H_zero_pi_FD_shift_eq_sec_mk
    (R : Type u) [CommRing R] (n : ℕ) {ι : Type} [Fintype ι] (e : ι → ℤ) :
    ∃ b : ℤ, ∀ d : ℤ, b ≤ d → ∀ c, HasNumerator (pi (fun k => FD R n (e k))) d c := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (free_eventually R n e)
  exact ⟨b, fun d hd c => (hasNumerator_iff _ d c).mpr (hb d hd c)⟩

end ProjSpaceCech.GradedModule
