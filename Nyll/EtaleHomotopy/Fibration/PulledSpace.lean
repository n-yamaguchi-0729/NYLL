/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PrincipalSections

/-!
# Base change of a discrete right action

We use the pullback with the base as the first factor. Both
the equivariance and the trivialization property of a section
can be checked by projecting to the original space.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RightSpace

open Labels

variable {G : Type u} [Group G] {S T U V : Scheme.{u}} (P : RightSpace G S) (f : T ⟶ S)

/-- The induced right translation on a pulled back space. -/
def pulledAct (g : G) : pullback f P.p ⟶ pullback f P.p :=
  pullback.lift (pullback.fst f P.p) (pullback.snd f P.p ≫ P.act g)
    (by rw [Category.assoc, P.over, pullback.condition])

@[reassoc]
theorem pulledAct_fst (g : G) : P.pulledAct f g ≫ pullback.fst f P.p = pullback.fst f P.p :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pulledAct_snd (g : G) :
    P.pulledAct f g ≫ pullback.snd f P.p = pullback.snd f P.p ≫ P.act g :=
  pullback.lift_snd _ _ _

/-- Pull a right space back along a morphism of base schemes. -/
def pulled : RightSpace G T where
  Y := pullback f P.p
  p := pullback.fst f P.p
  act := P.pulledAct f
  one := by
    apply pullback.hom_ext
    · rw [pulledAct_fst, Category.id_comp]
    · rw [pulledAct_snd, P.one, Category.comp_id, Category.id_comp]
  mul g h := by
    apply pullback.hom_ext
    · rw [pulledAct_fst, Category.assoc, pulledAct_fst, pulledAct_fst]
    · rw [pulledAct_snd, P.mul, Category.assoc, pulledAct_snd, pulledAct_snd_assoc]
  over := P.pulledAct_fst f

/-- The second projection from a pulled-back right space. -/
abbrev down : (P.pulled f).Y ⟶ P.Y := pullback.snd f P.p

@[reassoc]
theorem down_over : P.down f ≫ P.p = (P.pulled f).p ≫ f := pullback.condition.symm

theorem shift_down (s : U ⟶ (P.pulled f).Y) (a : Labels U G) :
    (P.pulled f).shift s a ≫ P.down f = P.shift (s ≫ P.down f) a := by
  rw [shift, shift, piecewise_comp]
  simp only [Category.assoc]
  exact congrArg (piecewise a) (funext fun i =>
    congrArg (s ≫ ·) (P.pulledAct_snd f i))

theorem pulled_ext {x y : U ⟶ (P.pulled f).Y} (hp : x ≫ (P.pulled f).p = y ≫ (P.pulled f).p)
    (hd : x ≫ P.down f = y ≫ P.down f) : x = y := pullback.hom_ext hp hd

/-- The lift of a section to a pullback. -/
def lift (x : U ⟶ T) (s : U ⟶ P.Y) (h : x ≫ f = s ≫ P.p) : U ⟶ (P.pulled f).Y :=
  pullback.lift x s h

@[reassoc]
theorem lift_over (x : U ⟶ T) (s : U ⟶ P.Y) (h : x ≫ f = s ≫ P.p) :
    P.lift f x s h ≫ (P.pulled f).p = x := pullback.lift_fst _ _ _

@[reassoc]
theorem lift_down (x : U ⟶ T) (s : U ⟶ P.Y) (h : x ≫ f = s ≫ P.p) :
    P.lift f x s h ≫ P.down f = s := pullback.lift_snd _ _ _

theorem pulled_trivializes (hp : P.IsPrincipal) (x : U ⟶ T) (s : U ⟶ P.Y)
    (h : x ≫ f = s ≫ P.p) : (P.pulled f).Trivializes x (P.lift f x s h) := by
  refine trivializes_iff.mpr ⟨P.lift_over _ _ _ _, ?_⟩
  intro V y z hy
  have hw : (y ≫ s) ≫ P.p = (z ≫ P.down f) ≫ P.p := by
    rw [Category.assoc, ← h, ← Category.assoc, hy, Category.assoc, Category.assoc, down_over]
  obtain ⟨a, ha⟩ := hp.transitive _ _ hw
  refine ⟨a, P.pulled_ext f ?_ ?_, ?_⟩
  · rw [shift_over, Category.assoc, lift_over, hy]
  · rw [shift_down, Category.assoc, lift_down, ha]
  · intro b hb
    apply hp.free (y ≫ s)
    have e := congrArg (· ≫ P.down f) hb
    rw [shift_down, Category.assoc, lift_down] at e
    exact e.trans ha.symm

end EtaleHomotopy.RightSpace
