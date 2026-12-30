/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Atlas

/-!
# Descent of the principal action

The atlas transitions are left translations, hence right translation
is compatible with the kernel pair. Descending it gives a principal
action and a canonical section with the original Čech cocycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.CoverCocycle.Atlas

open Labels Copies

variable {G : Type u} [Group G] {S U T : Scheme.{u}} {f : U ⟶ S}
  {C : CoverCocycle G f} (A : C.Atlas)

/-- Right translation of the labels on the chart. -/
def right (U : Scheme.{u}) (g : G) : Copies U G ⟶ Copies U G :=
  Copies.desc fun i => ι U (i * g)

@[reassoc (attr := simp)]
theorem ι_right (i g : G) : ι U i ≫ right U g = ι U (i * g) := Sigma.ι_comp_desc _ _

theorem into_right (x : T ⟶ U) (a : Labels T G) (g : G) :
    into x a ≫ right U g = into x (a * LocallyConstant.const _ g) := by
  apply Labels.hom_ext a
  intro i
  rw [← Category.assoc, comp_into, pull_part, into_const, Category.assoc, ι_right, comp_into,
    pull_mul, pull_part]
  exact (into_const _ (i * g)).symm

theorem compatible_right (g : G) : Compatible C (right U g ≫ A.chart) := by
  intro T x y h a
  rw [← Category.assoc, ← Category.assoc, into_right, into_right, A.transition x y h, mul_assoc]

variable [Etale f] [Surjective f]

/-- The descended right translation. -/
def act (g : G) : A.Y ⟶ A.Y := A.desc _ (A.compatible_right g)

@[reassoc]
theorem chart_act (g : G) : A.chart ≫ A.act g = right U g ≫ A.chart :=
  A.chart_desc _ (A.compatible_right g)

/-- The descended translations are a right action over the base. -/
def rightSpace : RightSpace G S where
  Y := A.Y
  p := A.p
  act := A.act
  one := by
    apply (cancel_epi A.chart).mp
    apply Copies.hom_ext
    intro i
    rw [chart_act, ι_right_assoc, mul_one, Category.comp_id]
  mul g h := by
    apply (cancel_epi A.chart).mp
    apply Copies.hom_ext
    intro i
    rw [chart_act, chart_act_assoc, chart_act, ι_right_assoc, ι_right_assoc, ι_right_assoc,
      mul_assoc]
  over g := by
    apply (cancel_epi A.chart).mp
    apply Copies.hom_ext
    intro i
    rw [chart_act_assoc, ι_right_assoc, chart_over, ι_fold_assoc, ι_fold_assoc]

/-- The distinguished local section is the identity summand. -/
def sectionOf : U ⟶ A.rightSpace.Y := ι U 1 ≫ A.chart

theorem orbit_sectionOf : A.rightSpace.orbit A.sectionOf = A.chart := by
  apply Copies.hom_ext
  intro g
  rw [RightSpace.orbit, Copies.desc, Copies.ι, Sigma.ι_comp_desc]
  change (ι U 1 ≫ A.chart) ≫ A.act g = ι U g ≫ A.chart
  rw [Category.assoc, chart_act, ι_right_assoc, one_mul]

theorem shift_sectionOf (x : T ⟶ U) (a : Labels T G) :
    A.rightSpace.shift (x ≫ A.sectionOf) a = into x a ≫ A.chart := by
  rw [← RightSpace.into_orbit, orbit_sectionOf]
  rfl

theorem sectionOf_trivializes : A.rightSpace.Trivializes f A.sectionOf := by
  change IsPullback (fold U G) (A.rightSpace.orbit A.sectionOf) f A.p
  rw [orbit_sectionOf]
  exact A.cartesian

/-- Effective descent of the scheme realizes the group cocycle. -/
def realization : C.Realization where
  P := A.rightSpace
  s := A.sectionOf
  trivializes := A.sectionOf_trivializes
  transition x y h := by
    have e := A.transition x y h 1
    rw [mul_one, ← A.shift_sectionOf, RightSpace.shift_one] at e
    exact (A.shift_sectionOf y _).trans e.symm

end EtaleHomotopy.CoverCocycle.Atlas
