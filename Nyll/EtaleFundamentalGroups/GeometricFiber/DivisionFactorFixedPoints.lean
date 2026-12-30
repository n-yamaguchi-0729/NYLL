/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DivisionFactorPullback

/-!
# Geometric fixed points of the actual twisted pullback

A point of the pullback is fixed by the twisted coefficient action
precisely when its first projection is fixed and its second projection
is a fixed sheet in the corresponding geometric fibre.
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

variable (hc : G.IsCommutative) (T : Type u) [Field T] [Algebra R T]

local notation "t" => Spec.algebraMap R T
local notation "a" => pullback.fst j A.r
local notation "b" => pullback.snd j A.r

variable (σ : T →ₐ[R] T) (c : C)

local notation "φ" => Spec.map (CommRingCat.ofHom σ.toRingHom)

/-- The original geometric points of the base fixed by the specified
coefficient action. -/
abbrev fixedBasePoints (q : X ⟶ Spec (.of R)) (τ : T →ₐ[R] T) :=
  {x : SchemeHomOver t q // Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.val = x.val}

/-- The actual fixed sheets over a point of the original group. -/
abbrev fixedSheets (z : G.AlgPoints hc T) :=
  {y : A.factorFiber hc T z // (φ ≫ y.val.val) ≫ A.labelDeck (-c) = y.val.val}

/-- The geometric fixed points of coefficient action and negative deck
translation on the pullback scheme itself. -/
abbrev twistedPullbackPoints :=
  {y : SchemeHomOver t (a ≫ j ≫ f) // (φ ≫ y.val) ≫ A.pullbackDeck j (-c) = y.val}

/-- The image of a fixed geometric point is fixed in the target group. -/
theorem imagePoint_fixed (x : fixedBasePoints T (j ≫ f) σ) :
    AlgPoints.map σ (imagePoint j hc T x.val) = imagePoint j hc T x.val := by
  apply AlgPoints.toPoint_injective
  exact Subtype.ext ((Category.assoc φ x.val.val j).symm.trans
    (congrArg (· ≫ j) x.property))

/-- The fixed-point equation on the pullback splits into the two
equations on the original geometric projections. -/
theorem pullbackDeck_fixed_iff (y : SchemeHomOver t (a ≫ j ≫ f)) :
    (φ ≫ y.val) ≫ A.pullbackDeck j (-c) = y.val ↔
      φ ≫ (y.val ≫ a) = y.val ≫ a ∧
        (φ ≫ (y.val ≫ b)) ≫ A.labelDeck (-c) = y.val ≫ b := by
  constructor
  · intro h
    constructor
    · simpa only [Category.assoc, A.pullbackDeck_fst] using congrArg (· ≫ a) h
    · simpa only [Category.assoc, A.pullbackDeck_snd] using congrArg (· ≫ b) h
  · rintro ⟨h₁, h₂⟩
    apply pullback.hom_ext
    · simpa only [Category.assoc, A.pullbackDeck_fst] using h₁
    · simpa only [Category.assoc, A.pullbackDeck_snd] using h₂

local notation "B" => fixedBasePoints T (j ≫ f) σ

private theorem fixedSheets_ext
    (x y : Σ p : B, A.fixedSheets hc T σ c (imagePoint j hc T p.val))
    (hx : x.1.val.val = y.1.val.val) (hy : x.2.val.val.val = y.2.val.val.val) :
    x = y := by
  obtain ⟨x, u⟩ := x
  obtain ⟨y, v⟩ := y
  have h : x = y := Subtype.ext (Subtype.ext hx)
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext (Subtype.ext (Subtype.ext hy)))

/-- Fixed points on the twisted pullback are exactly fixed sheets over
fixed points of the base, with the actual scheme projections as coordinates. -/
def twistedPullbackEquiv :
    A.twistedPullbackPoints j T σ c ≃
      Σ x : B, A.fixedSheets hc T σ c (imagePoint j hc T x.val) where
  toFun y :=
    let h := (A.pullbackDeck_fixed_iff j T σ c y.val).mp y.property
    ⟨⟨A.basePoint j T y.val, h.1⟩, A.sheetPoint j hc T y.val, h.2⟩
  invFun x := ⟨A.liftSheetPoint j hc T x.1.val x.2.val, by
    apply (A.pullbackDeck_fixed_iff j T σ c _).mpr
    rw [A.liftSheetPoint_fst, A.liftSheetPoint_snd]
    exact ⟨x.1.property, x.2.property⟩⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact pullback.hom_ext (A.liftSheetPoint_fst j hc T _ _) (A.liftSheetPoint_snd j hc T _ _)
  right_inv x := by
    apply A.fixedSheets_ext j hc T σ c
    · exact A.liftSheetPoint_fst j hc T _ _
    · exact A.liftSheetPoint_snd j hc T _ _

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
