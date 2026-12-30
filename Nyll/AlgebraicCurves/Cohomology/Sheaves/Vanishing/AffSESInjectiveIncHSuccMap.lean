/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafAffSESConnectingHom

/-! # Injectivity when the preceding cohomology map is onto -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

private theorem injective_last {R : Type u} [CommRing R] {A B C D : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (p : Function.Exact f g) (q : Function.Exact g h) (hs : Function.Surjective f) :
    Function.Injective h := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y, rfl⟩ := (q x).mp hx
  exact (p y).mpr (hs y)

theorem AffSES.injective_inc_HSuccMap_of_forall_subsingleton_HSucc_of_surjective_proj_H0Map
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)
    (h₃ : ∀ i : ℕ, Subsingleton (F₃.HSucc K i))
    (hsurj : Function.Surjective (S.proj.H0Map K)) :
    ∀ i : ℕ, Function.Injective (S.inc.HSuccMap K i) := by
  let T := LES.sequence K S
  intro i
  cases i with
  | zero => exact injective_last (T.before 0) (T.after 0) hsurj
  | succ i =>
    have : Subsingleton (LinearCech.Next (F₃.d K) i) := h₃ i
    exact injective_last (T.exactBefore i) (T.exactAfter i) (fun _ => ⟨0, Subsingleton.elim _ _⟩)

end AlgebraicGeometry.OModulePresheaf
