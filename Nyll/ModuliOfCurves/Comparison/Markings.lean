/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Lifting paths after choosing a marking

Let a functor from a category of charts and paths to a groupoid record
the change of marking along each arrow. A choice of marking is an arrow
from a fixed object of the target. Paths lift with that initial marking,
including backwards changes of chart. If the categories with a marking
are connected and simply connected, the functor presents the fundamental
groupoid of the original category.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison.Markings

open CategoryTheory CategoryTheory.FreeGroupoid

universe u v s t

variable {K : Type u} [Category.{v} K] {H : Type s} [Groupoid.{t} H]
  (ρ : K ⥤ H) (a : H)

/-- Forget the marking on a path of marked objects. -/
def forget : FreeGroupoid (StructuredArrow a ρ) ⥤ FreeGroupoid K :=
  lift (StructuredArrow.proj a ρ ⋙ FreeGroupoid.of K)

/-- Underlying object of the presentation. -/
abbrev underlying (x : FreeGroupoid K) : K := x.as.as

/-- Choosing an arrow to the image gives a marked object. -/
abbrev marked (x : FreeGroupoid K) (b : a ⟶ (lift ρ).obj x) :
    FreeGroupoid (StructuredArrow a ρ) :=
  mk (StructuredArrow.mk (T := ρ) (Y := underlying x) b)

theorem forget_map {x y : StructuredArrow a ρ} (f : x ⟶ y) :
    (forget ρ a).map (homMk f) = homMk f.right :=
  lift_map_homMk _ f

/-- The marking at an object of the groupoid. -/
abbrev label (x : FreeGroupoid (StructuredArrow a ρ)) :
    a ⟶ (lift ρ).obj ((forget ρ a).obj x) :=
  (underlying x).hom

theorem path_endpoint {x y : FreeGroupoid (StructuredArrow a ρ)} (p : x ⟶ y) :
    label ρ a x ≫ (lift ρ).map ((forget ρ a).map p) = label ρ a y := by
  induction p with
  | homMk f =>
    rw [forget_map]
    exact (congrArg (_ ≫ ·) (lift_map_homMk ρ f.right)).trans (StructuredArrow.w f)
  | inv f ih =>
    rw [Functor.map_inv, Functor.map_inv, IsIso.comp_inv_eq]
    exact ih.symm
  | comp f g hf hg =>
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hf, hg]

private theorem invert_eq {G : Type*} [Groupoid G] {u v : G} {f g : u ⟶ v}
    (h : f = g) : inv f = inv g := by
  subst g
  rfl

/-- Lift a path to the category with a marking. The stated endpoint
condition is both necessary and sufficient. -/
theorem lift_path {x y : FreeGroupoid K} (p : x ⟶ y)
    (b : a ⟶ (lift ρ).obj x) (c : a ⟶ (lift ρ).obj y)
    (h : b ≫ (lift ρ).map p = c) :
    ∃ q : marked ρ a x b ⟶ marked ρ a y c, (forget ρ a).map q = p := by
  induction p with
  | homMk f =>
    rw [lift_map_homMk] at h
    exact ⟨homMk (StructuredArrow.homMk f h), forget_map ρ a _⟩
  | inv f ih =>
    rw [Functor.map_inv, IsIso.comp_inv_eq] at h
    obtain ⟨q, hq⟩ := ih c b h.symm
    exact ⟨inv q, (Functor.map_inv _ _).trans (invert_eq hq)⟩
  | comp f g hf hg =>
    rw [Functor.map_comp, ← Category.assoc] at h
    obtain ⟨u, hu⟩ := hf b _ rfl
    obtain ⟨v, hv⟩ := hg _ c h
    refine ⟨u ≫ v, ?_⟩
    rw [Functor.map_comp, hu, hv]
    rfl

/-- Marked paths with the same endpoints are unique up to the relations
in the path groupoid, so the change of marking detects paths. -/
theorem faithful_of_unique
    (h : ∀ a : H, Quiver.IsThin (FreeGroupoid (StructuredArrow a ρ))) :
    (lift ρ).Faithful where
  map_injective {x y p q} he := by
    obtain ⟨u, hu⟩ := lift_path ρ _ p (𝟙 _) _ (Category.id_comp _)
    obtain ⟨v, hv⟩ := lift_path ρ _ q (𝟙 _) _ ((Category.id_comp _).trans he.symm)
    have huq : u = v := (h _ _ _).elim u v
    exact hu.symm.trans ((congrArg (forget ρ _).map huq).trans hv)

/-- Given paths between every pair of marked objects, every change of marking occurs. -/
theorem full_of_connected
    (h : ∀ (a : H) (x y : FreeGroupoid (StructuredArrow a ρ)), Nonempty (x ⟶ y)) :
    (lift ρ).Full where
  map_surjective {x y} f := by
    obtain ⟨p⟩ := h _ (marked ρ _ x (𝟙 _)) (marked ρ _ y f)
    exact ⟨(forget ρ _).map p, (Category.id_comp _).symm.trans (path_endpoint ρ _ p)⟩

/-- A criterion in terms of the path groupoids of the categories of markings.
For a one-object target it is enough to check one marking category. -/
theorem presentation
    (hne : ∀ a : H, Nonempty (StructuredArrow a ρ))
    (hc : ∀ (a : H) (x y : FreeGroupoid (StructuredArrow a ρ)), Nonempty (x ⟶ y))
    (hu : ∀ a : H, Quiver.IsThin (FreeGroupoid (StructuredArrow a ρ))) :
    (lift ρ).IsEquivalence where
  faithful := faithful_of_unique ρ hu
  full := full_of_connected ρ hc
  essSurj := ⟨fun a => by
    obtain ⟨x⟩ := hne a
    exact ⟨mk x.right, ⟨(asIso x.hom).symm⟩⟩⟩

end Nyll.ModuliOfCurves.Comparison.Markings
