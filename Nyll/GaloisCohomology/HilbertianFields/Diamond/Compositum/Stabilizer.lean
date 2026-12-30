/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Commutator
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# A translate and a finite field of constants

Suppose an intermediate field is fixed by the intersection of two
normal subgroups. On that field, elements of the subgroups commute.
If one subgroup fixes a finite Galois extension, fixing one primitive
constant puts an automorphism in that subgroup.
-/

@[expose] public section

namespace HilbertianFields.Diamond

open Filter IntermediateField
open scoped commutatorElement

variable {K Ω I : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {N : IntermediateField K Ω} {H J : Subgroup Gal(Ω/K)} [H.Normal] [J.Normal]
  {u : Gal(Ω/K)} {D : Ultrafilter I}

/-- The restriction of an element of one branch to the intermediate
field is determined by its action on the translate by the other branch. -/
theorem fixed_of_branch_translate (hsub : H ⊓ J ≤ N.fixingSubgroup)
    (hu : u ∈ H) {σ : Gal(Ω/K)} (hσ : σ ∈ J) (z : N) (h : σ (u z) = u z) :
    σ (z : Ω) = z := by
  have hk := Subgroup.commutator_le_inf J H
    (Subgroup.commutator_mem_commutator (J.inv_mem hσ) (H.inv_mem hu))
  have he := (N.mem_fixingSubgroup_iff _).mp (hsub ⟨hk.2, hk.1⟩) z z.property
  rw [commutatorElement_def, inv_inv, inv_inv] at he
  change σ.symm (u.symm (σ (u z))) = z at he
  rw [h, u.symm_apply_apply, σ.symm_apply_eq] at he
  exact he.symm

/-- A coordinatewise automorphism fixing the translate also fixes the
original germ if its coordinates almost always lie in the other branch. -/
theorem germ_fixed_of_branch_translate (hsub : H ⊓ J ≤ N.fixingSubgroup)
    (hu : u ∈ H) (σ : I → Gal(Ω/K)) (hσ : ∀ᶠ i in D.toFilter, σ i ∈ J)
    (z : Germ D.toFilter N)
    (h : germAction D σ (germAction D (fun _ ↦ u) (germMap D z)) =
      germAction D (fun _ ↦ u) (germMap D z)) :
    germAction D σ (germMap D z) = germMap D z := by
  induction z using Germ.inductionOn with
  | _ f =>
    apply Germ.coe_eq.mpr
    filter_upwards [hσ, Germ.coe_eq.mp h] with i hi he
    exact fixed_of_branch_translate hsub hu hi (f i) he

/-- A single translated germ and one constant suffice to recover the
original separable germ over a Hilbert point when the second branch
is the fixing subgroup of a finite Galois extension. -/
theorem mem_adjoin_of_branch_translate [IsGalois K Ω] {E : IntermediateField K Ω}
    [IsGalois K E] [FiniteDimensional K E] (hsub : H ⊓ E.fixingSubgroup ≤ N.fixingSubgroup)
    (hu : u ∈ H) {ι : Type*} {x : ι → Germ D.toFilter K} (hx : IsHilbertPoint K x)
    (z : Germ D.toFilter N) (hz : IsSeparable (adjoin K (Set.range (germMap (E := Ω) D ∘ x)))
      (germMap (E := Ω) D z)) :
    ∃ c : Ω, germMap (E := Ω) D z ∈ adjoin (adjoin K (Set.range (germMap (E := Ω) D ∘ x)))
      {algebraMap Ω (Germ D.toFilter Ω) c, germAction D (fun _ ↦ u) (germMap D z)} := by
  obtain ⟨t, ht⟩ := Field.exists_primitive_element K E
  have he : K⟮t.val⟯ = E := by rw [← lift_adjoin_simple, ht, IntermediateField.lift_top]
  refine ⟨t.val, hx.mem_adjoin_of_fixed _ ((Set.finite_singleton _).insert _) ?_ hz ?_⟩
  · rw [Set.forall_mem_insert, Set.forall_mem_singleton]
    exact ⟨((Algebra.IsSeparable.isSeparable K t.val).map
      (IsScalarTower.toAlgHom K Ω (Germ D.toFilter Ω))
      (IsScalarTower.toAlgHom K Ω (Germ D.toFilter Ω)).injective).tower_top _,
      (actionOverTuple Ω x (fun _ ↦ u)).isSeparable_iff.mpr hz⟩
  intro σ hσ
  rw [Set.forall_mem_insert, Set.forall_mem_singleton] at hσ
  refine germ_fixed_of_branch_translate hsub hu σ ?_ z hσ.2
  have hc : ∀ᶠ i in D.toFilter, σ i t.val = t.val := Germ.coe_eq.mp hσ.1
  refine hc.mono fun i hi ↦ (E.mem_fixingSubgroup_iff _).mpr ?_
  rw [← he]
  exact (forall_mem_adjoin_smul_eq_self_iff K (S := {t.val}) (σ i)).mpr
    (Set.forall_mem_singleton.mpr hi)

end HilbertianFields.Diamond
