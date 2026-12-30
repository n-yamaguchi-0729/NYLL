/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyForget

/-!
# A concrete group for a local system on a pointed homotopy type

A marked system can be specified on any concrete model. Its group maps
bijectively onto the fiber over the corresponding zero class. An arrow
matching the zero classes determines a unique homomorphism between the
groups, even if it is only given after localization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem.Homotopy

/-- The object of the pointed localization is represented by a preconnected space. -/
def Preconnected (T : HoPointedSSet.{u}) : Prop :=
  ∃ X : PointedSSet.{u}, X.right.IsPreconnected ∧ pointedHomotopyType.obj X = T

/-- A choice of a marked coefficient system on a preconnected simplicial model. -/
structure Model (M : AddCommGrpCat.{u}) (q : ℕ) (T : HoPointedSSet.{u}) where
  /-- A concrete object of the localization. -/
  space : PointedSSet.{u}
  /-- The space is preconnected. -/
  connected : space.right.IsPreconnected
  /-- The type presented by this space. -/
  eq : pointedHomotopyType.obj space = T
  /-- The marked system, with an arbitrary initial class. -/
  data : BasedClass M q space

namespace Model

variable {M : AddCommGrpCat.{u}} {q : ℕ} {T U V : HoPointedSSet.{u}}

variable (a : Model M q T)

/-- The cohomology group on the chosen space. -/
abbrev group : AddCommGrpCat.{u} := a.data.group

/-- Record an element of the group as a marked class. -/
def includeValue (x : a.group) : Classes M q T :=
  action (eqToHom a.eq.symm) ((comparison M q a.space).hom (a.data.valueClass x))

theorem includeValue_mk {X : PointedSSet.{u}} (c : X.right.IsPreconnected)
    (b : BasedClass M q X) (x : b.group) :
    (mk X c rfl b).includeValue x = (comparison M q X).hom (b.valueClass x) :=
  action_id _

theorem includeValue_injective : Function.Injective a.includeValue := by
  obtain ⟨X, h, rfl, b⟩ := a
  intro x y he
  rw [includeValue_mk, includeValue_mk] at he
  exact b.valueClass_injective ((CategoryTheory.isIso_iff_bijective
    (comparison M q X).hom).mp (comparison M q X).isIso_hom |>.injective <| he)

theorem erase_includeValue (x : a.group) :
    (erase M q).app (op T) (a.includeValue x) = a.includeValue 0 := by
  obtain ⟨X, h, rfl, b⟩ := a
  rw [includeValue_mk, includeValue_mk]
  exact erase_comparison (b.withValue x)

theorem exists_includeValue (x : Classes M q T)
    (hx : (erase M q).app (op T) x = a.includeValue 0) :
    ∃ y, a.includeValue y = x := by
  obtain ⟨X, h, rfl, b⟩ := a
  have hb := (CategoryTheory.isIso_iff_bijective _).mp (comparison M q X).isIso_hom
  obtain ⟨z, rfl⟩ := hb.surjective x
  obtain ⟨d, rfl⟩ := MarkedCohomology.exists_rep z
  rw [includeValue_mk, erase_comparison] at hx
  obtain ⟨v, hv⟩ := BasedClass.exists_withValue (a := d) (b := b)
    (BasedClass.toClass_eq_iff.mp (hb.injective hx))
  exact ⟨v, (includeValue_mk h b v).trans
    (congrArg (comparison M q X).hom (BasedClass.toClass_eq_iff.mpr hv.symm))⟩

/-- Every marked class is represented in the cohomology of a concrete system. -/
theorem exists_model (h : Preconnected T) (x : Classes M q T) :
    ∃ a : Model M q T, a.includeValue 0 = (erase M q).app (op T) x := by
  obtain ⟨X, hc, rfl⟩ := h
  have hb := (CategoryTheory.isIso_iff_bijective _).mp (comparison M q X).isIso_hom
  obtain ⟨z, rfl⟩ := hb.surjective x
  obtain ⟨d, rfl⟩ := MarkedCohomology.exists_rep z
  exact ⟨mk X hc rfl d, (includeValue_mk hc d 0).trans (erase_comparison d).symm⟩

end Model

end EtaleHomotopy.LocalSystem.Homotopy
