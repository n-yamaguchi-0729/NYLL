/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyAction

/-!
# Pullback on a prescribed pair of local systems

Marked systems match along a localized morphism when the zero classes
correspond. Pullback between such systems is unique on a preconnected
source. Its characterization on all classes gives functoriality.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem.Homotopy

variable {M : AddCommGrpCat.{u}} {q : ℕ} {X Y Z : PointedSSet.{u}}

/-- Pullback through every zigzag can be realized on the cohomology groups. -/
theorem hasPull (M : AddCommGrpCat.{u}) (q : ℕ)
    (f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y) : HasPull M q f := by
  apply Localization.Construction.hom_induction_fixed_source
    (W := pointedWeakEquivalences) (X := X)
    (fun ⦃B⦄ l ↦ HasPull M q (Y := B) l) _ _ _ f
  · exact fun a ↦ ⟨a, 𝟙 _, fun x ↦ ConcreteCategory.congr_hom
      (pull_id (X := X) (M := M) (q := q)) (a.valueClass x)⟩
  · intro A B l φ h
    exact h.comp (hasPull_map M q l)
  · intro A B l hl φ h
    apply h.comp
    exact hasPull_inverse M q l hl _ (by
      have he := (Localization.Construction.wIso l hl).hom_inv_id
      rw [Localization.Construction.wIso_hom] at he
      exact he)

variable {f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y}
  {g : pointedHomotopyType.obj Y ⟶ pointedHomotopyType.obj Z}
  {a : BasedClass M q Y} {b : BasedClass M q X} {c : BasedClass M q Z}

/-- Choose the marked system on the source in advance by giving its zero class. -/
theorem exists_pullHom (h : pull f (a.valueClass 0) = b.valueClass 0) :
    ∃ k : a.group ⟶ b.group, ∀ x, pull f (a.valueClass x) = b.valueClass (k x) := by
  obtain ⟨d, p, hp⟩ := hasPull M q f a
  rw [hp] at h
  obtain ⟨i, hi, _⟩ := BasedClass.toClass_eq_iff.mp h
  refine ⟨p ≫ (cohomologyFunctor X.right q).map i.hom, fun x ↦ ?_⟩
  rw [hp]
  exact BasedClass.toClass_eq_iff.mpr ⟨i, hi, rfl⟩

/-- The pullback homomorphism with prescribed coefficients on the two models. -/
def pullHom (h : pull f (a.valueClass 0) = b.valueClass 0) : a.group ⟶ b.group :=
  (exists_pullHom h).choose

theorem pullHom_spec (h : pull f (a.valueClass 0) = b.valueClass 0) (x : a.group) :
    pull f (a.valueClass x) = b.valueClass (pullHom h x) :=
  (exists_pullHom h).choose_spec x

variable [X.right.IsPreconnected]

theorem pullHom_unique (h : pull f (a.valueClass 0) = b.valueClass 0)
    (k : a.group ⟶ b.group) (hk : ∀ x, pull f (a.valueClass x) = b.valueClass (k x)) :
    pullHom h = k := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ b.valueClass_injective ?_
  exact (pullHom_spec h x).symm.trans (hk x)

theorem pullHom_comp (hf : pull f (a.valueClass 0) = b.valueClass 0)
    (hg : pull g (c.valueClass 0) = a.valueClass 0)
    (h : pull (f ≫ g) (c.valueClass 0) = b.valueClass 0) :
    pullHom h = pullHom hg ≫ pullHom hf := by
  apply pullHom_unique
  intro x
  rw [pull_comp, ConcreteCategory.comp_apply, pullHom_spec hg, pullHom_spec hf]
  rfl

theorem pullHom_id
    (h : pull (𝟙 (pointedHomotopyType.obj X)) (b.valueClass 0) = b.valueClass 0) :
    pullHom h = 𝟙 _ := by
  apply pullHom_unique
  intro x
  rw [pull_id]
  rfl

end EtaleHomotopy.LocalSystem.Homotopy
