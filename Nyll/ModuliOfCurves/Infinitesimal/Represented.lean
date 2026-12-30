/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Endomorphisms of a representable base change

The pullback of a represented family is represented by the pullback in
the site. Transport the endomorphism, its action on a further restriction
and its fixed sections simultaneously.
-/

@[expose] public section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] {A D X Z : C}
  {p : X ⟶ A} {d : D ⟶ A} {z : A ⟶ D} {π : Z ⟶ X} {b : Z ⟶ D}
  {T Y : Cᵒᵖ ⥤ Type v} {a : T ⟶ yoneda.obj X} {β : T ⟶ yoneda.obj D}
  {c : Y ⟶ T} {δ : Y ⟶ yoneda.obj A} {n : ℕ}

/-- A nonidentity endomorphism yields a nonidentity map on the representing
object, with the same reduction and the same fixed sections. -/
theorem exists_represented_endomorphism
    (sq : IsPullback π b p d) (ht : IsPullback a β (yoneda.map p) (yoneda.map d))
    (hc : IsPullback c δ β (yoneda.map z))
    (f : T ⟶ T) (hf : f ≫ β = β) (hred : c ≫ f = c) (hne : f ≠ 𝟙 T)
    (s : Fin n → (A ⟶ X))
    (hfix : ∀ i, ∃ t : yoneda.obj D ⟶ T, t ≫ β = 𝟙 _ ∧
      t ≫ a = yoneda.map (d ≫ s i) ∧ t ≫ f = t) :
    ∃ g : Z ⟶ Z, g ≠ 𝟙 Z ∧ g ≫ b = b ∧
      (∀ (W : C) (j : W ⟶ Z) (y : W ⟶ A), j ≫ b = y ≫ z → j ≫ g = j) ∧
      ∀ i, ∃ τ : D ⟶ Z, τ ≫ b = 𝟙 _ ∧ τ ≫ π = d ≫ s i ∧ τ ≫ g = τ := by
  let e : yoneda.obj Z ≅ T := (sq.map yoneda).isoIsPullback _ _ ht
  have eb : e.hom ≫ β = yoneda.map b := (sq.map yoneda).isoIsPullback_hom_snd _ _ ht
  have ei : e.inv ≫ yoneda.map b = β := (sq.map yoneda).isoIsPullback_inv_snd _ _ ht
  have ep : e.inv ≫ yoneda.map π = a := (sq.map yoneda).isoIsPullback_inv_fst _ _ ht
  let g := yoneda.preimage (e.hom ≫ f ≫ e.inv)
  have eg : yoneda.map g = e.hom ≫ f ≫ e.inv := yoneda.map_preimage _
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    rw [h, yoneda.map_id] at eg
    apply (cancel_epi e.hom).mp
    apply (cancel_mono e.inv).mp
    rw [Category.assoc, ← eg, Category.comp_id, Iso.hom_inv_id]
  · apply yoneda.map_injective
    rw [yoneda.map_comp, eg, Category.assoc, Category.assoc, ei, hf, eb]
  · intro W j y hj
    have h : (yoneda.map j ≫ e.hom) ≫ β = yoneda.map y ≫ yoneda.map z := by
      rw [Category.assoc, eb, ← yoneda.map_comp, hj, yoneda.map_comp]
    have h' : (yoneda.map j ≫ e.hom) ≫ f = yoneda.map j ≫ e.hom := by
      simpa only [← Category.assoc, hc.lift_fst] using
        congrArg (hc.lift _ _ h ≫ ·) hred
    apply yoneda.map_injective
    rw [yoneda.map_comp, eg, ← Category.assoc, ← Category.assoc, h', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · intro i
    obtain ⟨t, ht, hp, he⟩ := hfix i
    refine ⟨yoneda.preimage (t ≫ e.inv), ?_, ?_, ?_⟩
    · apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, Category.assoc, ei, ht, yoneda.map_id]
    · apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, Category.assoc, ep, hp]
    · apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, eg, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc, he]

end Nyll.ModuliOfCurves.Infinitesimal
