/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Diagram

/-!
# Changing the local models of a diagram of finite local systems

Conjugate the transition isomorphisms by arbitrary identifications in
the charts. We record the cocycle using the equality of functors for
a composite change of chart, without strictifying the diagram.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison.Diagram

open CategoryTheory

universe u v w

section

variable {U V W : Type u} [Category.{u} U] [Category.{u} V] [Category.{u} W]
  {A A' : U ⥤ FintypeCat.{u}} {B B' : V ⥤ FintypeCat.{u}} {C C' : W ⥤ FintypeCat.{u}}

private theorem conjugate_id (E : U ⥤ U) (h : E = 𝟭 U) (a : A ≅ A') :
    a.hom ≫ eqToHom (show A' = E ⋙ A' by rw [h]; rfl) ≫ Functor.whiskerLeft E a.inv =
      eqToHom (show A = E ⋙ A by rw [h]; rfl) := by
  subst E
  apply NatTrans.ext
  funext x
  change a.hom.app x ≫ 𝟙 _ ≫ a.inv.app x = 𝟙 _
  rw [Category.id_comp, Iso.hom_inv_id_app]

private theorem conjugate_comp (F : U ⥤ V) (G : V ⥤ W) (H : U ⥤ W) (h : H = F ⋙ G)
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C') (p : A' ⟶ F ⋙ B') (q : B' ⟶ G ⋙ C') :
    a.hom ≫ (p ≫ Functor.whiskerLeft F q ≫
        eqToHom (show F ⋙ G ⋙ C' = H ⋙ C' by rw [h]; rfl)) ≫ Functor.whiskerLeft H c.inv =
      (a.hom ≫ p ≫ Functor.whiskerLeft F b.inv) ≫
        Functor.whiskerLeft F (b.hom ≫ q ≫ Functor.whiskerLeft G c.inv) ≫
        eqToHom (show F ⋙ G ⋙ C = H ⋙ C by rw [h]; rfl) := by
  subst H
  apply NatTrans.ext
  funext x
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj,
    eqToHom_refl, Category.comp_id, Category.assoc, Iso.inv_hom_id_app_assoc]

end

variable {D : Type w} [Category.{v} D] {P : D ⥤ Cat.{u, u}}
  (L : Systems P) {A : ∀ d, P.obj d ⥤ FintypeCat.{u}}
  (a : ∀ d, A d ≅ chart L.obj d) {d e i : D}

/-- The transition isomorphism in the new chart models. -/
def relabel (f : d ⟶ e) : A d ≅ (P.map f).toFunctor ⋙ A e := by
  have := transition_iso f L
  exact a d ≪≫ asIso (transition f L.obj) ≪≫ Functor.isoWhiskerLeft (P.map f).toFunctor (a e).symm

theorem relabel_id (d : D) : (relabel L a (𝟙 d)).hom = eqToHom (by rw [P.map_id]; rfl) := by
  change (a d).hom ≫ transition (𝟙 d) L.obj ≫
      Functor.whiskerLeft (P.map (𝟙 d)).toFunctor (a d).inv = _
  rw [transition_id]
  exact conjugate_id _ (by rw [P.map_id]; rfl) (a d)

theorem relabel_comp (f : d ⟶ e) (g : e ⟶ i) :
    (relabel L a (f ≫ g)).hom = (relabel L a f).hom ≫
      Functor.whiskerLeft (P.map f).toFunctor (relabel L a g).hom ≫
      eqToHom (by rw [P.map_comp]; rfl) := by
  change (a d).hom ≫ transition (f ≫ g) L.obj ≫
      Functor.whiskerLeft (P.map (f ≫ g)).toFunctor (a i).inv = _
  rw [transition_comp]
  exact conjugate_comp (P.map f).toFunctor (P.map g).toFunctor (P.map (f ≫ g)).toFunctor
    (by rw [P.map_comp]; rfl) (a d) (a e) (a i) (transition f L.obj) (transition g L.obj)

theorem relabel_naturality (f : d ⟶ e) (x : P.obj d) :
    (relabel L a f).hom.app x ≫ (a e).hom.app ((P.map f).toFunctor.obj x) =
      (a d).hom.app x ≫ L.obj.map (step (P := P) f x) := by
  change ((a d).hom.app x ≫ L.obj.map (step (P := P) f x) ≫
    (a e).inv.app _) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

end Nyll.ModuliOfCurves.Comparison.Diagram
