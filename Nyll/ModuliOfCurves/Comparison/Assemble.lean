/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Diagram

/-!
# Assembling a system from its restrictions

The formulas on a path and a change of chart are useful separately.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory

universe u v w

variable {D : Type w} [Category.{v} D] {P : D ⥤ Cat.{u, u}}

namespace Diagram

private theorem undo {C : Type u} [Category.{u} C] (F : C ⥤ FintypeCat.{u})
    {x y : C} (h : F.obj y = F.obj x) (k : x = y) :
    eqToHom h ≫ F.map (eqToHom k) = 𝟙 _ := by
  subst y
  simpa only [eqToHom_refl, Category.id_comp] using F.map_id x

private theorem undo_assoc {C : Type u} [Category.{u} C] (F : C ⥤ FintypeCat.{u})
    {x y : C} (h : F.obj y = F.obj x) (k : x = y) {z : FintypeCat.{u}} (p : F.obj y ⟶ z) :
    eqToHom h ≫ F.map (eqToHom k) ≫ p = p := by
  rw [← Category.assoc, undo, Category.id_comp]

variable (fib : ∀ d, P.obj d ⥤ FintypeCat.{u})

theorem chart_id_eq (d : D) : fib d = (P.map (𝟙 d)).toFunctor ⋙ fib d := by
  rw [P.map_id]
  rfl

theorem chart_comp_eq {d e i : D} (f : d ⟶ e) (g : e ⟶ i) :
    (P.map f).toFunctor ⋙ (P.map g).toFunctor ⋙ fib i =
      (P.map (f ≫ g)).toFunctor ⋙ fib i := by
  rw [P.map_comp]
  rfl

variable (hom : ∀ {d e : D} (f : d ⟶ e), fib d ⟶ (P.map f).toFunctor ⋙ fib e)
  (one : ∀ d, hom (𝟙 d) = eqToHom (chart_id_eq fib d))
  (mul : ∀ d e i (f : d ⟶ e) (g : e ⟶ i), hom (f ≫ g) =
    hom f ≫ Functor.whiskerLeft (P.map f).toFunctor (hom g) ≫
      eqToHom (chart_comp_eq fib f g))

/-- A functor on the category of paths and changes of chart. -/
def assemble : Grothendieck P ⥤ FintypeCat.{u} where
  obj x := (fib x.base).obj x.fiber
  map {x y} p := (hom p.base).app x.fiber ≫ (fib y.base).map p.fiber
  map_id x := by
    simp only [Grothendieck.id_base, one, eqToHom_app, Grothendieck.id_fiber]
    exact undo _ _ _
  map_comp p q := by
    simp only [Grothendieck.comp_base, mul, NatTrans.comp_app, Functor.whiskerLeft_app,
      eqToHom_app, Grothendieck.comp_fiber, Functor.map_comp, Category.assoc,
      NatTrans.naturality_assoc, Functor.comp_map]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (undo_assoc _ _ _ _))

theorem assemble_step {d e : D} (f : d ⟶ e) (x : P.obj d) :
    (assemble fib hom one mul).map (step (P := P) f x) = (hom f).app x := by
  exact (congrArg ((hom f).app x ≫ ·) ((fib e).map_id _)).trans (Category.comp_id _)

theorem assemble_chart {d : D} {x y : P.obj d} (p : x ⟶ y) :
    (assemble fib hom one mul).map ((Grothendieck.ι P d).map p) = (fib d).map p := by
  simp only [Grothendieck.ι, assemble, one, eqToHom_app, Functor.map_comp]
  exact undo_assoc _ _ _ _

end Diagram

end Nyll.ModuliOfCurves.Comparison
