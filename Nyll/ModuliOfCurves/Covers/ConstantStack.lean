/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Stackification
public import Mathlib.CategoryTheory.SingleObj

/-!
# The classifying stack of a constant group

Over every test scheme the initial groupoid has one object with
automorphism group G and the restriction functors are identities.
We take its fppf stackification, so morphisms can be locally constant
and objects can be nontrivial forms of the distinguished object.
The larger hom universe is used by the construction of Tag 02ZN.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.ClassifyingStack

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Prod

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (G : Type u) [Group G]

/-- The category of trivial objects with constant transition elements. -/
abbrev trivial := CategoryTheory.Prod.snd (SingleObj G) (BigFppfOver B S hS)

theorem trivial_fibred : (trivial B S hS G).IsFiberedInGroupoids where
  exists_lift := by
    intro V U f x hx
    subst U
    exact ⟨(x.1, V), 𝟙 x.1 ×ₘ f, IsHomLift.map (trivial B S hS G) (𝟙 x.1 ×ₘ f)⟩
  unique_lift := by
    intro x y z φ ψ f h
    have he : (ψ.1 ≫ inv φ.1) ≫ φ.1 = ψ.1 := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨(ψ.1 ≫ inv φ.1) ×ₘ f, ⟨rfl, Prod.hom_ext he h⟩, ?_⟩
    intro k hk
    refine Prod.hom_ext ?_ hk.1
    apply (cancel_mono φ.1).mp
    exact (congrArg (·.1) hk.2).trans he.symm

/-- Lift the hom sets to the universe in which the associated stack is constructed. -/
abbrev large :=
  BasedCategory.ulift.{u, u + 1, u, u + 1, u + 1, 0}
    (BasedCategory.ofFunctor (trivial B S hS G))

theorem large_fibred : (large B S hS G).p.IsFiberedInGroupoids :=
  BasedCategory.isFiberedInGroupoids_ulift _ (trivial_fibred B S hS G)

instance large_isFibered : (large B S hS G).p.IsFibered := (large_fibred B S hS G).isFibered

local notation "P" => BasedCategory.p (large B S hS G)
local notation "J" => BigFppfOver.topology B S hS

/-- The classifying stack BG, defined by the constant groupoid and fppf stackification. -/
abbrev BG := (P).stageThreeProj J

theorem BG_isStack : (BG B S hS G).IsStack J :=
  (Functor.isStackification_toStageThree.{0} P J).1

theorem BG_in_groupoids : (BG B S hS G).IsFiberedInGroupoids :=
  Cover.associated_in_groupoids (large_fibred B S hS G)

/-- The tautological object on a test, before taking the associated stack. -/
abbrev liftObject (d : BigFppfOver B S hS) : (large B S hS G).obj :=
  (BasedCategory.uliftUp.{u, u + 1, u, u + 1, u + 1, 0}
    (BasedCategory.ofFunctor (trivial B S hS G))).obj (SingleObj.star G, d)

/-- Its image is the trivial torsor of BG. -/
abbrev trivialObject (d : BigFppfOver B S hS) :=
  ((P).toStageThree J).obj (liftObject B S hS G d)

/-- The chosen object over the identity of the base. -/
abbrev baseTest : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))

/-- The actual point of the base of the trivial object, accounting for the comparison
of the projection with the projection before stackification. -/
abbrev basePoint {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ S) :
    Spec (.of Ω) ⟶ (BG B S hS G ⋙ BigFppfOver.toScheme B S hS).obj
      (trivialObject B S hS G (baseTest B S hS)) :=
  Cover.imagePoint _ (Cover.associated_over (p := P))
    (liftObject B S hS G (baseTest B S hS)) z

end Nyll.ModuliOfCurves.ClassifyingStack
