/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.FintypeCat

/-!
# Local systems on a diagram of path categories

Use the Grothendieck construction to include changes of chart as well as
the paths in the charts. Finite local systems carry both kinds of arrow
to isomorphisms. A choice of a chart object gives an evaluation functor.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory

universe u v w

variable {D : Type w} [Category.{v} D] (P : D ⥤ Cat.{u, u})

/-- Local systems invert every path and every change of chart. -/
def locallyConstant : ObjectProperty (Grothendieck P ⥤ FintypeCat.{u}) :=
  fun F => ∀ ⦃x y⦄ (p : x ⟶ y), IsIso (F.map p)

/-- Finite local systems on a diagram of path categories. -/
abbrev Systems := (locallyConstant P).FullSubcategory

/-- The finite set over an object of a chart. -/
def evaluate (x : Grothendieck P) : Systems P ⥤ FintypeCat.{u} :=
  (locallyConstant P).ι ⋙ (evaluation _ _).obj x

namespace Diagram

variable {P} {d e i : D} (f : d ⟶ e) (g : e ⟶ i)

/-- The arrow which just changes the test and carries the constant path. -/
def step (f : d ⟶ e) (x : P.obj d) :
    (Grothendieck.ι P d).obj x ⟶ (Grothendieck.ι P e).obj ((P.map f).toFunctor.obj x) :=
  ⟨f, 𝟙 _⟩

theorem decompose {x y : Grothendieck P} (a : x ⟶ y) :
    a = step (P := P) a.base x.fiber ≫ (Grothendieck.ι P y.base).map a.fiber := by
  refine Grothendieck.ext _ _ (Category.comp_id a.base).symm ?_
  simp only [step, Grothendieck.ι, Grothendieck.comp_fiber]
  erw [(P.map (𝟙 y.base)).toFunctor.map_id, Category.id_comp, eqToHom_trans_assoc]

theorem step_id (x : P.obj d) :
    step (P := P) (𝟙 d) x =
      (Grothendieck.ι P d).map (eqToHom (by rw [P.map_id]; rfl)) := by
  refine Grothendieck.ext _ _ rfl ?_
  dsimp only [step, Grothendieck.ι]
  erw [Category.comp_id, eqToHom_trans]
  rfl

private theorem four_eqToHom {C : Type*} [Category* C] {a b c d e : C}
    (p : a = b) (q : b = c) (r : c = d) (s : d = e) (t : a = e) :
    eqToHom t = eqToHom p ≫ eqToHom q ≫ eqToHom r ≫ eqToHom s := by
  rw [eqToHom_trans, eqToHom_trans, eqToHom_trans]

theorem step_comp (x : P.obj d) :
    step (P := P) (f ≫ g) x =
      step (P := P) f x ≫ step (P := P) g ((P.map f).toFunctor.obj x) ≫
        (Grothendieck.ι P i).map (eqToHom (by rw [P.map_comp]; rfl)) := by
  refine Grothendieck.ext _ _ (congrArg (f ≫ ·) (Category.comp_id g).symm) ?_
  simp only [step, Grothendieck.ι, Grothendieck.comp_fiber]
  erw [Category.comp_id, (P.map (g ≫ 𝟙 i)).toFunctor.map_id,
    (P.map (𝟙 i)).toFunctor.map_id, Category.id_comp, Category.id_comp]
  exact four_eqToHom (C := P.obj i) _ _ _ _ _

variable (F : Grothendieck P ⥤ FintypeCat.{u})

/-- Restriction to one chart. -/
abbrev chart (d : D) : P.obj d ⥤ FintypeCat.{u} := Grothendieck.ι P d ⋙ F

/-- The transition between two chart restrictions. -/
def transition : chart F d ⟶ (P.map f).toFunctor ⋙ chart F e :=
  Functor.whiskerRight (Grothendieck.ιNatTrans (F := P) f) F

theorem transition_id (d : D) :
    transition (𝟙 d) F = eqToHom (by rw [P.map_id]; rfl) := by
  apply NatTrans.ext
  funext x
  change F.map (step (P := P) (𝟙 d) x) = _
  rw [step_id, eqToHom_map, eqToHom_map, eqToHom_app]

theorem transition_comp :
    transition (f ≫ g) F = transition f F ≫
      Functor.whiskerLeft (P.map f).toFunctor (transition g F) ≫
      eqToHom (by rw [P.map_comp]; rfl) := by
  apply NatTrans.ext
  funext x
  change F.map (step (P := P) (f ≫ g) x) = _
  rw [step_comp, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map,
    NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
  rfl

theorem transition_iso (L : Systems P) : IsIso (transition f L.obj) := by
  have : ∀ x, IsIso ((transition f L.obj).app x) :=
    fun x => L.property (step (P := P) f x)
  exact NatIso.isIso_of_isIso_app _

end Diagram

end Nyll.ModuliOfCurves.Comparison
