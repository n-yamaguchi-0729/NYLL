/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyModel

/-!
# Pullback of a marked model and comparison of the associated groups

The zero class determines the marked system. The pullback is uniquely
determined by its action on classes and therefore composes without any
coherence conditions on our choices of representatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem.Homotopy.Model

variable {M : AddCommGrpCat.{u}} {q : ℕ} {T U V : HoPointedSSet.{u}}
  {a : Model M q T} {b : Model M q U} {c : Model M q V}
  {f : T ⟶ U} {g : U ⟶ V}

/-- A concrete representative of the pullback. -/
def pullback (b : Model M q U) (f : T ⟶ U) (h : Preconnected T) : Model M q T :=
  (exists_model h (action f (b.includeValue 0))).choose

theorem pullback_zero (b : Model M q U) (f : T ⟶ U) (h : Preconnected T) :
    (b.pullback f h).includeValue 0 = action f (b.includeValue 0) := by
  refine (exists_model h (action f (b.includeValue 0))).choose_spec.trans ?_
  rw [erase_action, erase_includeValue]

theorem exists_map (h : action f (b.includeValue 0) = a.includeValue 0) :
    ∃ k : b.group ⟶ a.group, ∀ x, action f (b.includeValue x) = a.includeValue (k x) := by
  obtain ⟨X, hx, rfl, A⟩ := a
  obtain ⟨Y, hy, rfl, B⟩ := b
  rw [includeValue_mk, includeValue_mk, action_comparison] at h
  have he := ((CategoryTheory.isIso_iff_bijective _).mp
    (comparison M q X).isIso_hom).injective h
  obtain ⟨k, hk⟩ := exists_pullHom (f := f) (a := B) (b := A) he
  refine ⟨k, fun x ↦ ?_⟩
  rw [includeValue_mk, includeValue_mk, action_comparison, hk]

/-- The unique homomorphism realizing a given pullback on the marked models. -/
def map (h : action f (b.includeValue 0) = a.includeValue 0) : b.group ⟶ a.group :=
  (exists_map h).choose

theorem map_spec (h : action f (b.includeValue 0) = a.includeValue 0) (x : b.group) :
    action f (b.includeValue x) = a.includeValue (map h x) :=
  (exists_map h).choose_spec x

theorem map_unique (h : action f (b.includeValue 0) = a.includeValue 0)
    (k : b.group ⟶ a.group) (hk : ∀ x, action f (b.includeValue x) = a.includeValue (k x)) :
    map h = k := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ a.includeValue_injective ?_
  exact (map_spec h x).symm.trans (hk x)

theorem map_id (h : action (𝟙 T) (a.includeValue 0) = a.includeValue 0) :
    map h = 𝟙 _ :=
  map_unique h _ fun x ↦ action_id (a.includeValue x)

theorem map_comp (hf : action f (b.includeValue 0) = a.includeValue 0)
    (hg : action g (c.includeValue 0) = b.includeValue 0)
    (h : action (f ≫ g) (c.includeValue 0) = a.includeValue 0) :
    map h = map hg ≫ map hf := by
  refine map_unique h _ fun x ↦ ?_
  rw [action_comp, map_spec hg, map_spec hf]
  rfl

end EtaleHomotopy.LocalSystem.Homotopy.Model
