/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.CouplePage

/-!
# The internal groups of the derived couple

The new internal group at `x` is the image of the internal map
starting at `x`. This indexing leaves its map to the new page
in degree zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

noncomputable section

variable {A B M : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]

/-- Descend an additive map along an epimorphism by its kernel criterion. -/
def descend (f : A →+ B) (hf : Function.Surjective f) (g : A →+ M)
    (hg : ∀ x, f x = 0 → g x = 0) : B →+ M :=
  f.liftOfSurjective hf ⟨g, fun x h ↦ hg x h⟩

theorem descend_apply (f : A →+ B) (hf : Function.Surjective f) (g : A →+ M)
    (hg : ∀ x, f x = 0 → g x = 0) (x : A) : descend f hf g hg (f x) = g x :=
  AddMonoidHom.liftOfRightInverse_comp_apply f _ (Function.rightInverse_surjInv hf)
    ⟨g, fun a h ↦ hg a h⟩ x

variable {r : ℤ} (C : ExactCouple.{u} r) {x y : Grade}

/-- The internal object on the next page. -/
abbrev derivedD (x : Grade) := AddCommGrpCat.of (C.i (x := x) rfl).range

/-- Projection onto the image of the internal map. -/
abbrev toDerivedD (x : Grade) : C.D x →+ C.derivedD x :=
  (C.i (x := x) rfl).rangeRestrict

/-- Inclusion of this image in its ambient group. -/
abbrev fromDerivedD (x : Grade) : C.derivedD x →+ C.D (lower x) :=
  (C.i (x := x) rfl).range.subtype

theorem toDerivedD_surjective (x : Grade) : Function.Surjective (C.toDerivedD x) :=
  AddMonoidHom.rangeRestrict_surjective _

theorem fromDerivedD_injective (x : Grade) : Function.Injective (C.fromDerivedD x) :=
  Subtype.val_injective

theorem from_toDerivedD (a : C.D x) :
    C.fromDerivedD x (C.toDerivedD x a) = C.i rfl a := rfl

theorem toDerivedD_eq_zero (h : lower x = y) (a : C.D x) :
    C.toDerivedD x a = 0 ↔ C.i h a = 0 := by
  subst y
  exact ⟨fun e ↦ congrArg (C.fromDerivedD x) e, fun e ↦ Subtype.ext e⟩

/-- Restriction of the internal map to successive images. -/
def derivedI (h : lower x = y) : C.derivedD x →+ C.derivedD y := by
  subst y
  exact (C.toDerivedD _).comp (C.fromDerivedD x)

theorem derivedI_toDerivedD (h : lower x = y) (a : C.D x) :
    C.derivedI h (C.toDerivedD x a) = C.toDerivedD y (C.i h a) := by
  subst y
  rfl

theorem fromDerivedD_derivedI (h : lower x = y) (a : C.derivedD x) :
    C.fromDerivedD y (C.derivedI h a) = C.i (congrArg lower h) (C.fromDerivedD x a) := by
  subst y
  rfl

end

end ExactCouple

end EtaleHomotopy
