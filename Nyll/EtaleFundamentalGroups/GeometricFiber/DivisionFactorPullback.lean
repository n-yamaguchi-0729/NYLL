/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DivisionFactorDeck

/-!
# Pullback of the division factor and its arithmetic action

Pull back the étale quotient to an arbitrary morphism into the group.
A constant translation remains a deck automorphism, and the two
projections recover the corresponding geometric point of the base and
the geometric point of the division fibre.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra ProCGroups

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable {G : RelativeGroupLaw R f} {m : ℕ+} {C : Type u} [AddCommGroup C]
variable {π : G.schemeKer m ⟶ Spec (.of (Multiplicative C → R))}
variable (A : G.ConstantMultiplicationFactor m (Spec.algebraMap R (Multiplicative C → R)) π)

variable {X : Scheme.{u}} (j : X ⟶ J)

omit [AddCommGroup C] in
/-- The actual pullback is finite étale over its base. -/
theorem finiteEtale_pullbackFst : IsFiniteEtale (pullback.fst j A.r) := by
  have : IsFiniteEtale A.r := A.isFiniteEtale_r
  infer_instance

omit [AddCommGroup C] in
/-- The actual pullback is surjective over its base. -/
theorem surjective_pullbackFst : Surjective (pullback.fst j A.r) := by
  have : Surjective A.r := A.surjective_r
  infer_instance

/-- Deck transformation induced by a constant label on the pullback. -/
def pullbackDeck (c : C) : pullback j A.r ⟶ pullback j A.r :=
  pullback.map j A.r j A.r (𝟙 X) (A.labelDeck c) (𝟙 J)
    ((Category.comp_id j).trans (Category.id_comp j).symm)
    ((Category.comp_id A.r).trans (A.labelDeck_over c).symm)

/-- The pulled-back deck transformation is invertible. -/
instance isIso_pullbackDeck (c : C) : IsIso (A.pullbackDeck j c) := by
  unfold pullbackDeck
  infer_instance

omit [AddCommGroup C] in
/-- The deck transformation is over the original point of the base. -/
theorem pullbackDeck_fst (c : C) :
    A.pullbackDeck j c ≫ pullback.fst j A.r = pullback.fst j A.r :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

omit [AddCommGroup C] in
/-- On the second projection one recovers the given label translation. -/
theorem pullbackDeck_snd (c : C) :
    A.pullbackDeck j c ≫ pullback.snd j A.r = pullback.snd j A.r ≫ A.labelDeck c :=
  pullback.lift_snd _ _ _

variable (hc : G.IsCommutative) (T : Type u) [Field T] [Algebra R T]

local notation "t" => Spec.algebraMap R T
local notation "a" => pullback.fst j A.r
local notation "b" => pullback.snd j A.r

/-- The point in the group given by the original morphism. -/
def imagePoint (x : SchemeHomOver t (j ≫ f)) : G.AlgPoints hc T :=
  AlgPoints.ofPoint ⟨x.val ≫ j, (Category.assoc _ _ _).trans x.property⟩

/-- The first projection on geometric points of the pullback. -/
def basePoint (y : SchemeHomOver t (a ≫ j ≫ f)) : SchemeHomOver t (j ≫ f) :=
  ⟨y.val ≫ a, (Category.assoc _ _ _).trans y.property⟩

/-- The second projection is a point of the geometric fibre over the
image of the base point under the original morphism. -/
def sheetPoint (y : SchemeHomOver t (a ≫ j ≫ f)) :
    A.factorFiber hc T (imagePoint j hc T (A.basePoint j T y)) := by
  have h : (y.val ≫ b) ≫ A.r = (y.val ≫ a) ≫ j := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have he : (y.val ≫ b) ≫ A.r ≫ f = t := by
    rw [← Category.assoc, h, Category.assoc]
    exact (A.basePoint j T y).property
  exact ⟨⟨_, he⟩, AlgPoints.toPoint_injective (Subtype.ext h)⟩

/-- A point of the base and a point of its actual fibre lift to the
geometric point of the pullback with these two coordinates. -/
def liftSheetPoint (x : SchemeHomOver t (j ≫ f))
    (y : A.factorFiber hc T (imagePoint j hc T x)) :
    SchemeHomOver t (a ≫ j ≫ f) := by
  have h : x.val ≫ j = y.val.val ≫ A.r :=
    congrArg (fun z : G.AlgPoints hc T => (AlgPoints.toPoint z).val) y.property.symm
  exact ⟨pullback.lift x.val y.val.val h, by
    rw [← Category.assoc, pullback.lift_fst, x.property]⟩

omit [AddCommGroup C] in
/-- The lift has the given base projection. -/
theorem liftSheetPoint_fst (x : SchemeHomOver t (j ≫ f))
    (y : A.factorFiber hc T (imagePoint j hc T x)) :
    (A.liftSheetPoint j hc T x y).val ≫ a = x.val := pullback.lift_fst _ _ _

omit [AddCommGroup C] in
/-- The lift has the given sheet projection. -/
theorem liftSheetPoint_snd (x : SchemeHomOver t (j ≫ f))
    (y : A.factorFiber hc T (imagePoint j hc T x)) :
    (A.liftSheetPoint j hc T x y).val ≫ b = y.val.val := pullback.lift_snd _ _ _

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
