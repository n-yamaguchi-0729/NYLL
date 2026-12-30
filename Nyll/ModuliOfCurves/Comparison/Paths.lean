/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Diagram
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory

/-!
# The path groupoid of a diagram of charts

Invert changes of test in the category of paths. Restriction along
this localization identifies the functor category on the resulting
groupoid with the finite local systems and preserves evaluation.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory

universe u v w s t

variable {D : Type w} [Category.{v} D] (P : D ⥤ Cat.{u, u})

/-- Paths in charts and changes of chart, with formal inverses for the latter. -/
abbrev Paths := CategoryTheory.FreeGroupoid (Grothendieck P)

/-- The universal map inverting all changes of chart. -/
abbrev toPaths := CategoryTheory.FreeGroupoid.of (Grothendieck P)

variable {P} {C : Type s} [Category.{t} C] (L : Grothendieck P ⥤ C)
  [L.IsLocalization ⊤]

/-- Restriction of finite local systems along a presentation of the path groupoid. -/
def restrictPaths : (C ⥤ FintypeCat.{u}) ⥤ Systems P :=
  ObjectProperty.lift (locallyConstant P) (Localization.whiskeringLeftFunctor' L ⊤ _)
    (fun A _ _ f => by
      have : IsIso (L.map f) := Localization.inverts L ⊤ f trivial
      exact A.map_isIso (L.map f))

instance restrictPaths_equivalence : (restrictPaths L).IsEquivalence where
  faithful := by
    constructor
    intro X Y a b h
    apply (Localization.whiskeringLeftFunctor' L ⊤ FintypeCat.{u}).map_injective
    exact congrArg (fun i : (restrictPaths L).obj X ⟶ (restrictPaths L).obj Y => i.hom) h
  full := by
    constructor
    intro X Y a
    obtain ⟨b, hb⟩ := (Localization.whiskeringLeftFunctor' L ⊤ FintypeCat.{u}).map_surjective
      (X := X) (Y := Y) a.hom
    refine ⟨b, (locallyConstant P).ι.map_injective ?_⟩
    exact hb
  essSurj := by
    constructor
    intro X
    have h : (⊤ : MorphismProperty (Grothendieck P)).IsInvertedBy X.obj :=
      fun _ _ f _ => X.property f
    exact ⟨Localization.lift X.obj h L, ⟨(locallyConstant P).isoMk (Localization.fac X.obj h L)⟩⟩

theorem restrictPaths_evaluate (x : Grothendieck P) :
    restrictPaths L ⋙ evaluate P x = (evaluation C FintypeCat.{u}).obj (L.obj x) := rfl

end Nyll.ModuliOfCurves.Comparison
