/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.SquareExtension
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Lifting

/-!
# Homotopy extension relative to endpoints

A path of maps can be adjusted to have any prescribed restriction in
the relative homotopy class of its restriction to a realized subcomplex.
The endpoints of the path on the whole complex remain fixed.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

namespace Square

variable (Z : TopCat.{u})

/-- Squares constant on the two sides corresponding to the path endpoints. -/
def relative : TopCat.{u} :=
  TopCat.of {H : C(I × I, Z) // ∀ z ∈ wall, H z = H (0, z.2)}

/-- Restrict a relative square to its bottom edge. -/
def bottom : relative Z ⟶ TopCat.of C(I, Z) :=
  TopCat.ofHom ⟨fun H ↦ H.val.comp ⟨fun t ↦ (0, t), by fun_prop⟩,
    (ContinuousMap.continuous_precomp _).comp continuous_subtypeVal⟩

/-- The bottom edge projection lifts against every realized monomorphism. -/
theorem bottom_lifting {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty (SSet.toTop.map i) (bottom Z) := by
  apply lifting
  intro n
  refine ⟨fun {H f} sq ↦ ?_⟩
  let H' : C(Cell.shell n, C(I × I, Z)) :=
    ⟨fun a ↦ (H a).val, continuous_subtypeVal.comp H.hom.continuous⟩
  have h (a : Cell.shell n) (z : I × I) (hz : z ∈ wall) :
      H' a z = f (Cell.inclusion n a) z.2 :=
    ((H a).property z hz).trans
      (congrArg (fun p : C(I, Z) ↦ p z.2) (ConcreteCategory.congr_hom sq.w a))
  obtain ⟨G, hG, hG'⟩ := extend (Cell.coords n) (Cell.inclusion_closed n)
    (Cell.range_inclusion n) f.hom H' h
  have hr (b : Cell.ambient n) (z : I × I) (hz : z ∈ wall) : G b z = G b (0, z.2) :=
    (hG b z hz).trans (hG b (0, z.2) (Or.inl rfl)).symm
  let L : Cell.ambient n ⟶ relative Z :=
    TopCat.ofHom ⟨fun b ↦ ⟨G b, hr b⟩, G.continuous.subtype_mk _⟩
  exact ⟨⟨L, ConcreteCategory.hom_ext _ _ (fun a ↦ Subtype.ext (hG' a)),
    ConcreteCategory.hom_ext _ _ (fun b ↦ ContinuousMap.ext fun t ↦
      hG b (0, t) (Or.inl rfl))⟩⟩

end Square

variable {Z : TopCat.{u}} {A B : SSet.{u}} (i : A ⟶ B) [Mono i]

/-- Adjust a family of paths with fixed endpoints on a subcomplex. -/
theorem adjust (f : C(|B|, C(I, Z))) (H : C(|A|, C(I × I, Z)))
    (h : ∀ a t, H a (0, t) = f (SSet.toTop.map i a) t)
    (h₀ : ∀ a s, H a (s, 0) = H a (0, 0)) (h₁ : ∀ a s, H a (s, 1) = H a (0, 1)) :
    ∃ G : C(|B|, C(I, Z)), (∀ x, G x 0 = f x 0) ∧ (∀ x, G x 1 = f x 1) ∧
      ∀ a t, G (SSet.toTop.map i a) t = H a (1, t) := by
  have hr (a : |A|) : ∀ z ∈ Square.wall, H a z = H a (0, z.2) := by
    rintro ⟨s, t⟩ (hs | ht | ht)
    · obtain rfl : s = 0 := hs
      rfl
    · obtain rfl : t = 0 := ht
      exact h₀ a s
    · obtain rfl : t = 1 := ht
      exact h₁ a s
  let H' : |A| ⟶ Square.relative Z :=
    TopCat.ofHom ⟨fun a ↦ ⟨H a, hr a⟩, H.continuous.subtype_mk _⟩
  have sq : CommSq H' (SSet.toTop.map i) (Square.bottom Z) (TopCat.ofHom f) :=
    ⟨ConcreteCategory.hom_ext _ _ fun a ↦ ContinuousMap.ext (h a)⟩
  have := Square.bottom_lifting Z i
  let edge : C(I, I × I) := ⟨fun t ↦ (1, t), by fun_prop⟩
  let G : C(|B|, C(I, Z)) :=
    ⟨fun x ↦ (sq.lift x).val.comp edge,
      (ContinuousMap.continuous_precomp edge).comp
        (continuous_subtypeVal.comp sq.lift.hom.continuous)⟩
  have he (x : |B|) (t : I) (ht : (1, t) ∈ Square.wall) : G x t = f x t :=
    ((sq.lift x).property (1, t) ht).trans
      (congrArg (fun p : C(I, Z) ↦ p t) (ConcreteCategory.congr_hom sq.fac_right x))
  exact ⟨G, fun x ↦ he x _ (Or.inr (Or.inl rfl)),
    fun x ↦ he x _ (Or.inr (Or.inr rfl)), fun a t ↦
      congrArg (fun p : Square.relative Z ↦ p.val (1, t))
        (ConcreteCategory.congr_hom sq.fac_left a)⟩

end EtaleHomotopy.CW
