/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionRightUnitor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionAssociator
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Splitting a tensor power of a section into two blocks -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

private theorem section_transport_iff {X : Scheme.{u}} {A B : X.Modules} {U : X.Opens}
    (e : A ≅ B) (x : Γ(A, U)) (y : Γ(B, U)) :
    e.hom.app U x = y ↔ e.inv.app U y = x := by
  constructor
  · rintro rfl
    rw [← CategoryTheory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id,
      Hom.id_app, CategoryTheory.id_apply]
  · rintro rfl
    rw [← CategoryTheory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id,
      Hom.id_app, CategoryTheory.id_apply]

/-- Splitting off the last n factors commutes with forming a power of a section. -/
theorem tensorPowAdd_inv_app_tensorPowSection
    {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} (g : Γ(L, U)) (m n : ℕ) :
    (tensorPowAdd L m n).inv.app U (tensorPowSection g (m + n)) =
      tensorSections (tensorPowSection g m) (tensorPowSection g n) := by
  induction n with
  | zero =>
    apply (section_transport_iff (tensorPowAdd L m 0) _ _).mp
    exact (rightUnitor_hom_app_tensorSections (tensorPowSection g m) (1 : Γ(X, U))).trans
      (one_smul _ _)
  | succ n ihSplit =>
    change (α_ (L.tensorPow m) (L.tensorPow n) L).hom.app U
      (((tensorPowAdd L m n).inv ▷ L).app U
        (tensorSections (tensorPowSection g (m + n)) g)) =
      tensorSections (tensorPowSection g m) (tensorSections (tensorPowSection g n) g)
    rw [whiskerRight_app_tensorSections, ihSplit, associator_hom_app_tensorSections]

/-- The addition comparison multiplies powers of the same local section. -/
theorem tensorPowAdd_hom_app_tensorSections_tensorPowSection
    {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} (g : Γ(L, U)) (m n : ℕ) :
    (Scheme.Modules.tensorPowAdd L m n).hom.app U
        (Scheme.Modules.tensorSections (L := L.tensorPow m) (M := L.tensorPow n)
          (Scheme.Modules.tensorPowSection g m) (Scheme.Modules.tensorPowSection g n)) =
      Scheme.Modules.tensorPowSection g (m + n) := by
  exact (section_transport_iff (tensorPowAdd L m n) _ _).mpr
    (tensorPowAdd_inv_app_tensorPowSection g m n)

end AlgebraicGeometry.Scheme.Modules
