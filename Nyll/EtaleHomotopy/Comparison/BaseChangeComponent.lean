/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeConstant
public import Nyll.EtaleHomotopy.Comparison.Constant

/-!
# Pulling back a constant sheaf in component coordinates

The canonical inverse image isomorphism acts on a locally constant
function by composition with the map on connected components.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.Comparison

open EtaleOpen

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (A : Ab.{u + 1})

/-- Pull a component function along the first projection from the
base change of an étale open. -/
def pullComponentSections :
    componentSections X A ⟶ (siteMap f).op ⋙ componentSections Y A where
  app V := AddCommGrpCat.ofHom
    { toFun := fun s c ↦ s (schemeComponents.map (SiteMap.fst f V.unop) c)
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality V W p := by
    apply ConcreteCategory.hom_ext
    intro s
    funext c
    have h := (schemeComponents.map_comp (SiteMap.fst f W.unop) p.unop.left).symm.trans
      ((schemeComponents.congr_map (SiteMap.map_fst f p.unop).symm).trans
        (schemeComponents.map_comp _ _))
    exact congrArg s (ConcreteCategory.congr_hom h c)

/-- The inverse image isomorphism of constant sheaves. -/
abbrev constantCoefficientsPullback :
    (constantSheaf (etaleTopology Y) Ab.{u + 1}).obj A ≅
      (inverseImage f).obj ((constantSheaf (etaleTopology X) Ab.{u + 1}).obj A) :=
  (sheafOfSystemPullback f _).app ((Functor.const _).obj A)

variable [LocallyNoetherianLevels X] [LocallyNoetherianLevels Y]

omit [LocallyNoetherianLevels Y] in
private theorem component_adjoint :
    (systemAdjunction X _).homEquiv ((Functor.const _).obj A) _
        ((constantSheafComponentsIso X).hom.app A) =
      Functor.whiskerLeft (whole X).op ((constantToComponentSections X).app A) := by
  erw [systemAdjunction_constant, Adjunction.homEquiv_unit, constantSheafComponentsIso_unit]
  rfl

/-- The inverse image unit agrees with the component formula under the
comparison for constant sheaves. -/
theorem unit_componentSections :
    ((siteAdjunction f _).unit.app ((constantSheaf (etaleTopology X) Ab.{u + 1}).obj A)).hom ≫
        Functor.whiskerLeft (siteMap f).op ((constantCoefficientsPullback f A).inv ≫
          (constantSheafComponentsIso Y).hom.app A).hom =
      ((constantSheafComponentsIso X).hom.app A).hom ≫ pullComponentSections f A := by
  let d : (componentSheafFunctor X).obj A ⟶
      (sitePushforward f _).obj ((componentSheafFunctor Y).obj A) := ⟨pullComponentSections f A⟩
  let b := (constantCoefficientsPullback f A).inv ≫ (constantSheafComponentsIso Y).hom.app A
  have k := sheafOfSystemPullback_homEquiv f ((Functor.const _).obj A) b
  have t : (sheafOfSystemPullback f _).hom.app ((Functor.const _).obj A) ≫ b =
      (constantSheafComponentsIso Y).hom.app A :=
    (constantCoefficientsPullback f A).hom_inv_id_assoc _
  have h : (siteAdjunction f _).homEquiv _ _ b = (constantSheafComponentsIso X).hom.app A ≫ d := by
    apply ((systemAdjunction X _).homEquiv ((Functor.const _).obj A) _).injective
    let D := (Functor.const (SimplexCategoryᵒᵖ)ᵒᵖ).obj A
    let R := (componentSheafFunctor Y).obj A
    have p := (systemAdjunction X _).homEquiv_naturality_right (X := D)
      ((constantSheafComponentsIso X).hom.app A) d
    have q := (congrArg ((systemAdjunction Y _).homEquiv D R) t).trans
      (component_adjoint (X := Y) A)
    have r := p.trans (congrArg (· ≫ (levelSystem X _).map d) (component_adjoint (X := X) A))
    exact k.symm.trans ((congrArg (· ≫ (levelSystemPushforward f _).hom.app R) q).trans r.symm)
  have hh := ((siteAdjunction f _).homEquiv_unit _ _ b).symm.trans h
  exact (sheafToPresheaf (etaleTopology X) _).congr_map hh

end EtaleHomotopy.Comparison
