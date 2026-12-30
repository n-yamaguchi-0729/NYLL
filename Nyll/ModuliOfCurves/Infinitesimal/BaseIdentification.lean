/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Represented

/-!
# Changing base identifications in a marked family

The bases of objects in a fibered category are only propositionally
equal to the specified test objects. Keep the base map of the model
isomorphism so the resulting sections are rational over that same base.
-/

@[expose] public section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] {A D X Z U V W : C}
  {p : X ⟶ A} {d : D ⟶ A} {z : A ⟶ D} {π : Z ⟶ X} {b : Z ⟶ D}
  {P T Y : Cᵒᵖ ⥤ Type v} {γ : P ⟶ yoneda.obj U}
  {q : T ⟶ P} {β : T ⟶ yoneda.obj V} {r : V ⟶ U}
  {j : Y ⟶ T} {δ : Y ⟶ yoneda.obj W} {l : W ⟶ V} {n : ℕ}

/-- Transport both the underlying family and the labels to the given scheme model. -/
theorem exists_marked_endomorphism (sq : IsPullback π b p d)
    (hu : U = A) (hv : V = D) (hw : W = A)
    (α : P ≅ yoneda.obj X) (hα : α.hom ≫ yoneda.map p = γ ≫ yoneda.map (eqToHom hu))
    (hq : IsPullback q β γ (yoneda.map r))
    (hr : r ≫ eqToHom hu = eqToHom hv ≫ d)
    (hj : IsPullback j δ β (yoneda.map l))
    (hl : l ≫ eqToHom hv = eqToHom hw ≫ z)
    (f : T ⟶ T) (hf : f ≫ β = β) (hred : j ≫ f = j) (hne : f ≠ 𝟙 T)
    (s : Fin n → (yoneda.obj U ⟶ P)) (hs : ∀ i, s i ≫ γ = 𝟙 _) (hi : Function.Injective s)
    (t : Fin n → (yoneda.obj V ⟶ T)) (ht : ∀ i, t i ≫ β = 𝟙 _)
    (htq : ∀ i, t i ≫ q = yoneda.map r ≫ s i) (htf : ∀ i, t i ≫ f = t i) :
    ∃ (s' : Fin n → (A ⟶ X)), (∀ i, s' i ≫ p = 𝟙 _) ∧ Function.Injective s' ∧
      ∃ g : Z ⟶ Z, g ≠ 𝟙 Z ∧ g ≫ b = b ∧
        (∀ (L : C) (a : L ⟶ Z) (y : L ⟶ A), a ≫ b = y ≫ z → a ≫ g = a) ∧
        ∀ i, ∃ τ : D ⟶ Z, τ ≫ b = 𝟙 _ ∧ τ ≫ π = d ≫ s' i ∧ τ ≫ g = τ := by
  subst U V W
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, yoneda.map_id] at hr hl hα
  subst r l
  have he : IsPullback α.hom γ (yoneda.map p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hα.trans (Category.comp_id _).symm⟩
  have hp : IsPullback (q ≫ α.hom) β (yoneda.map p) (yoneda.map d) := by
    simpa only [Category.comp_id] using hq.paste_horiz he
  let s' (i : Fin n) := yoneda.preimage (s i ≫ α.hom)
  have es (i : Fin n) : yoneda.map (s' i) = s i ≫ α.hom := yoneda.map_preimage _
  refine ⟨s', ?_, ?_, exists_represented_endomorphism sq hp hj f hf hred hne s' ?_⟩
  · intro i
    apply yoneda.map_injective
    rw [yoneda.map_comp, es, Category.assoc, hα, hs, yoneda.map_id]
  · intro i j e
    exact hi ((cancel_mono α.hom).mp ((es i).symm.trans ((congrArg yoneda.map e).trans (es j))))
  · intro i
    refine ⟨t i, ht i, ?_, htf i⟩
    rw [← Category.assoc, htq, Category.assoc, yoneda.map_comp, es]

end Nyll.ModuliOfCurves.Infinitesimal
