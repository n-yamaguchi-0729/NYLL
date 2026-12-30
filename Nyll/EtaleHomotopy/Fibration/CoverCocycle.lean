/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PrincipalSections

/-!
# Čech cocycles of principal fibrations

Use generalized points of double and triple fiber products to
record the transition functions of a principal fibration. The
orientation is that transport from the first trivialization to
the second is left multiplication by the transition function.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open Labels

/-- A discrete group cocycle on the Čech nerve of a map of schemes. -/
structure CoverCocycle (G : Type u) [Group G] {U S : Scheme.{u}} (f : U ⟶ S) where
  /-- The value at a generalized point of the double overlap. -/
  c : ∀ {T : Scheme.{u}} (x y : T ⟶ U), x ≫ f = y ≫ f → Labels T G
  /-- The values come from the double overlap itself. -/
  naturality : ∀ {V T : Scheme.{u}} (p : V ⟶ T) (x y : T ⟶ U) (h : x ≫ f = y ≫ f),
    pull p (c x y h) = c (p ≫ x) (p ≫ y) (by rw [Category.assoc, h, Category.assoc])
  /-- The cocycle equation on the triple overlap. -/
  triangle : ∀ {T : Scheme.{u}} (x y z : T ⟶ U) (h : x ≫ f = y ≫ f) (k : y ≫ f = z ≫ f),
    c x z (h.trans k) = c y z k * c x y h

namespace CoverCocycle

variable {G : Type u} [Group G] {S U T V : Scheme.{u}} {f : U ⟶ S}
  (C : CoverCocycle G f)

@[simp]
theorem refl (x : T ⟶ U) : C.c x x rfl = 1 :=
  mul_left_cancel ((C.triangle x x x rfl rfl).symm.trans (mul_one _).symm)

theorem symm (x y : T ⟶ U) (h : x ≫ f = y ≫ f) :
    C.c y x h.symm = (C.c x y h)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((C.triangle x y x h h.symm).symm.trans (C.refl x))

/-- Realization by an equivariantly trivialized object over the base. -/
structure Realization where
  /-- The descended right space. -/
  P : RightSpace G S
  /-- A section over the cover. -/
  s : U ⟶ P.Y
  /-- The section is a trivialization. -/
  trivializes : P.Trivializes f s
  /-- The original transition functions compare the two pullbacks of the section. -/
  transition : ∀ {T : Scheme.{u}} (x y : T ⟶ U) (h : x ≫ f = y ≫ f),
    P.shift (y ≫ s) (C.c x y h) = x ≫ s

variable {C} (R : C.Realization)

theorem Realization.principal [Etale f] [Surjective f] : R.P.IsPrincipal :=
  ⟨U, f, inferInstance, inferInstance, R.s, R.trivializes⟩

/-- The cocycle given by a section of a principal fibration. -/
def ofSection {P : RightSpace G S} {s : U ⟶ P.Y} (hs : P.Trivializes f s) :
    CoverCocycle G f where
  c x y h := ((hs.comp y).transitive (x ≫ s) (by rw [Category.assoc, hs.over, h])).choose
  naturality p x y h := by
    apply hs.free (p ≫ y)
    conv_lhs => rw [Category.assoc, ← RightSpace.comp_shift]
    exact (congrArg (p ≫ ·)
      ((hs.comp y).transitive (x ≫ s) (by rw [Category.assoc, hs.over, h])).choose_spec).trans
      ((Category.assoc p x s).symm.trans
        ((hs.comp (p ≫ y)).transitive ((p ≫ x) ≫ s)
          (by rw [Category.assoc, hs.over, Category.assoc, h, Category.assoc])).choose_spec.symm)
  triangle x y z h k := by
    apply hs.free z
    rw [RightSpace.shift_mul]
    have e₁ := ((hs.comp y).transitive (x ≫ s) (by rw [Category.assoc, hs.over, h])).choose_spec
    have e₂ := ((hs.comp z).transitive (y ≫ s) (by rw [Category.assoc, hs.over, k])).choose_spec
    have e₃ := ((hs.comp z).transitive (x ≫ s) (by rw [Category.assoc, hs.over, h, k])).choose_spec
    rw [e₂, e₁, e₃]

theorem ofSection_transition {P : RightSpace G S} {s : U ⟶ P.Y}
    (hs : P.Trivializes f s) (x y : T ⟶ U) (h : x ≫ f = y ≫ f) :
    P.shift (y ≫ s) ((ofSection hs).c x y h) = x ≫ s :=
  ((hs.comp y).transitive (x ≫ s) (by rw [Category.assoc, hs.over, h])).choose_spec

end CoverCocycle

end EtaleHomotopy
