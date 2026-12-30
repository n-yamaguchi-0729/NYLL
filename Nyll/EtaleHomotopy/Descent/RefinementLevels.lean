/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementHomotopy
public import Nyll.EtaleHomotopy.Descent.SectionChains
public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Refinements and homotopies on the small étale site

For a fixed base, the levels of the covering form a simplicial object
of the small étale site. A homotopy in the sense of Friedlander induces
a combinatorial homotopy on that object and hence a chain homotopy on
its presheaf of sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X : Scheme.{u}} (U : EtaleDiagram X allDegrees)

/-- The levels of an augmented étale diagram as a simplicial object over the base. -/
def levels : SimplicialObject X.Etale where
  obj n := U.levelOpen n.unop.len
  map {m n} a := MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
    (A := U.levelOpen m.unop.len) (B := U.levelOpen n.unop.len)
    (U.map a.unop trivial trivial) (U.map_π a.unop trivial trivial)
  map_id n := MorphismProperty.Over.Hom.ext (U.map_id n.unop.len trivial)
  map_comp a b := MorphismProperty.Over.Hom.ext (U.map_comp b.unop a.unop trivial trivial trivial)

variable {U} {V : EtaleDiagram X allDegrees} (φ : U.Hom V (𝟙 X))

/-- A refinement over the identity induces a morphism in each level of the site. -/
def Hom.levels : U.levels ⟶ V.levels where
  app m := MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
    (A := U.levelOpen m.unop.len) (B := V.levelOpen m.unop.len)
    (φ.app m.unop.len trivial) ((φ.w _ _).trans (Category.comp_id _))
  naturality _ _ a := MorphismProperty.Over.Hom.ext (φ.naturality a.unop trivial trivial)

variable {φ} {ψ : U.Hom V (𝟙 X)} (H : Homotopy φ ψ)

/-- An augmented homotopy provides prism operators in the small étale site. -/
def Homotopy.levels : SimplicialObject.Homotopy φ.levels ψ.levels :=
  combinatorialHomotopyOfFamily
    (fun n a ↦ MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
      (A := U.levelOpen n) (B := V.levelOpen n) (H.app n a)
      ((H.w n a).trans (Category.comp_id _)))
    (fun b a ↦ MorphismProperty.Over.Hom.ext (H.naturality b a))
    (fun n ↦ MorphismProperty.Over.Hom.ext (H.zero n))
    (fun n ↦ MorphismProperty.Over.Hom.ext (H.one n))

/-- The representable presheaf written with sections as subtypes of scheme maps,
so evaluating it on the levels of `U` gives `U.sectionPresheaf` definitionally. -/
def simplexRepresentable (X : Scheme.{u}) : X.Etale ⥤ X.Etaleᵒᵖ ⥤ Type u where
  obj A :=
    { obj B := {s : B.unop.left ⟶ A.left // s ≫ A.hom = B.unop.hom}
      map f := TypeCat.ofHom fun s ↦ ⟨f.unop.left ≫ s.val, by
        rw [Category.assoc, s.property]
        exact MorphismProperty.Over.w f.unop⟩
      map_id _ := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Category.id_comp _)
      map_comp _ _ := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Category.assoc _ _ _) }
  map f :=
    { app _ := TypeCat.ofHom fun s ↦ ⟨s.val ≫ f.left, by
        rw [Category.assoc, MorphismProperty.Over.w f, s.property]⟩
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun s ↦
        Subtype.ext (Category.assoc _ _ _) }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (Category.comp_id _))
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (Category.assoc _ _ _).symm)

variable (φ)

/-- A refinement acts on sections by postcomposition. -/
def Hom.mapSectionPresheaf : U.sectionPresheaf ⟶ V.sectionPresheaf :=
  (flipFunctor _ _ _).map (Functor.whiskerRight φ.levels (simplexRepresentable X))

variable (R : Ab.{u + 1})

/-- The induced chain map, natural in the test object. -/
def Hom.mapSectionChains : U.sectionChains R ⟶ V.sectionChains R :=
  Functor.whiskerRight φ.mapSectionPresheaf ((SSet.chainComplexFunctor _).obj R)

variable {φ}

/-- The chain maps induced on sections over any test object by homotopic
refinements are chain homotopic. -/
def Homotopy.sectionChains (T : X.Etaleᵒᵖ) :
    _root_.Homotopy ((φ.mapSectionChains R).app T) ((ψ.mapSectionChains R).app T) :=
  (H.levels.whiskerRight (simplexRepresentable X ⋙ (evaluation _ _).obj T)).sSetChainComplexMap R

end EtaleDiagram

/-- The diagram of levels, functorial in the actual maps of hypercovers. -/
def Hypercover.levelsFunctor (X : Scheme.{u}) : Hypercover X ⥤ SimplicialObject X.Etale where
  obj U := U.levels
  map φ := φ.down.levels
  map_id _ := rfl
  map_comp _ _ := rfl

end EtaleHomotopy
