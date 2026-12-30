/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.FiltrationProjectivity
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Projectivity in an interval of a filtration -/

public section

namespace ProCGroups.FiniteAlgebra

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Quotienting by a submodule contained in the lower term preserves the graded module. -/
noncomputable def filtrationGradeQuotientEquiv (A B T : Submodule R M)
    (hTB : T ≤ B) :
    (A ⧸ B.comap A.subtype) ≃ₗ[R]
      ((A.map T.mkQ) ⧸ (B.map T.mkQ).comap (A.map T.mkQ).subtype) := by
  let q := T.mkQ
  let A' := A.map q
  let B' := (B.map q).comap A'.subtype
  let f : A →ₗ[R] A' := (q.comp A.subtype).codRestrict A' (fun x => ⟨x.val, x.property, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let r := B'.mkQ.comp f
  have hr : Function.Surjective r := B'.mkQ_surjective.comp hf
  have hker : B.comap A.subtype = LinearMap.ker r := by
    ext x
    change x.val ∈ B ↔ B'.mkQ (f x) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change x.val ∈ B ↔ q x.val ∈ B.map q
    constructor
    · exact fun hx => ⟨x.val, hx, rfl⟩
    · rintro ⟨y, hy, hx⟩
      have hqt : q (x.val - y) = 0 := by rw [map_sub, hx, sub_self]
      have ht : x.val - y ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hqt
      exact sub_add_cancel x.val y ▸ B.add_mem (hTB ht) hy
  exact (Submodule.quotEquivOfEq _ _ hker).trans (r.quotKerEquivOfSurjective hr)

/-- In a descending filtration, projectivity of the intervening grades implies
projectivity of the corresponding quotient of the original submodules. -/
theorem projective_of_filtered_interval (U : ℕ → Submodule R M) (hU : Antitone U)
    {a b : ℕ} (hab : a ≤ b)
    (hP : ∀ i, a ≤ i → i < b → Module.Projective R (U i ⧸ (U (i + 1)).comap (U i).subtype)) :
    Module.Projective R (U a ⧸ (U b).comap (U a).subtype) := by
  let T := U b
  let F (i : ℕ) := (U (a + i)).map T.mkQ
  have hF : Antitone F := fun x y hxy => Submodule.map_mono (hU (Nat.add_le_add_left hxy a))
  have hLast : F (b - a) = ⊥ := by
    change (U (a + (b - a))).map T.mkQ = ⊥
    rw [Nat.add_sub_of_le hab]
    exact T.mkQ_map_self
  have hGrade (i : ℕ) (hi : i < b - a) :
      Module.Projective R (F i ⧸ (F (i + 1)).comap (F i).subtype) := by
    have hai : a ≤ a + i := Nat.le_add_right a i
    have hib : a + i < b := by omega
    let : Module.Projective R (U (a + i) ⧸ (U (a + i + 1)).comap (U (a + i)).subtype) :=
      hP (a + i) hai hib
    exact Module.Projective.of_equiv (filtrationGradeQuotientEquiv
      (U (a + i)) (U (a + i + 1)) T (hU hib))
  let : Module.Projective R (F 0) :=
    projective_of_finite_descending_filtration F hF (b - a) hLast hGrade 0 (Nat.zero_le _)
  have hBot : (T.map T.mkQ).comap (F 0).subtype = ⊥ := by
    rw [T.mkQ_map_self]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  let e := (filtrationGradeQuotientEquiv (U a) T T le_rfl).trans
    (Submodule.quotEquivOfEqBot _ hBot)
  exact Module.Projective.of_equiv e.symm

end ProCGroups.FiniteAlgebra
