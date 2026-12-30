/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.TopologicalType.ConnectedComponents
public import Nyll.EtaleHomotopy.TopologicalType.Pointed
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Mathlib.CategoryTheory.Category.Pointed

/-!
# Pointed components of the étale topological type

Friedlander, Proposition 5.2. At every rigid hypercover the marked
vertex projects to the chosen geometric point of the base. The
component comparison is consequently a natural isomorphism in
pro-objects of pointed sets, before forgetting the distinguished point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Connected components of a pointed simplicial set, pointed by the
component containing its distinguished vertex. -/
def pointedπ₀ : PointedSSet.{u} ⥤ Pointed.{u} where
  obj K := Pointed.of (SSet.π₀.mk (baseVertex K))
  map f := ⟨SSet.mapπ₀ f.right, congrArg SSet.π₀.mk (map_baseVertex f)⟩
  map_id _ := Pointed.Hom.ext (funext fun x => SSet.mapπ₀_id_apply x)
  map_comp f g := Pointed.Hom.ext (funext fun x => SSet.mapπ₀_comp_apply f.right g.right x)

namespace PointedBase

variable {P : PointFamily.{u}} {i : P.ι}

/-- Components of the base, pointed by the image of the geometric point. -/
def pointedComponents (P : PointFamily.{u}) (i : P.ι) : PointedBase P i ⥤ Pointed.{u} where
  obj X := Pointed.of (componentOfVertex X.right.obj (X.hom (P.pt i)))
  map {X Y} f :=
    ⟨SSet.mapπ₀ (components.map f.right.hom), by
      have e : X.hom ≫ f.right.hom.app (op ⦋0⦌) = Y.hom := StructuredArrow.w f
      exact congrArg (fun a : P.spec i ⟶ Y.right.obj _⦋0⦌ =>
        componentOfVertex Y.right.obj (a (P.pt i))) e⟩
  map_id X := Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom ((components ⋙ SSet.π₀Functor).map_id X.right.obj) x)
  map_comp f g := Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom
      ((components ⋙ SSet.π₀Functor).map_comp f.right.hom g.right.hom) x)

/-- The pointed comparison induced by augmentation at a single rigid hypercover. -/
def stageπ₀Iso (X : PointedBase P i) (U : HRR P X.right.obj) :
    pointedπ₀.obj (stage X U) ≅ (pointedComponents P i).obj X := by
  have := LocallyNoetherianLevels.level (X := X.right.obj) (op ⦋0⦌)
  refine Pointed.Iso.mk
    (Equiv.ofBijective _ (HRR.ordinary X.right U).bijective_mapπ₀_augmentation) ?_
  change SSet.mapπ₀ (components.map (HRR.ordinary X.right U).augmentation)
      (SSet.π₀.mk (SSet.yonedaEquiv (SSet.const (vertex X U)))) =
    componentOfVertex X.right.obj (X.hom (P.pt i))
  erw [SSet.yonedaEquiv_const]
  exact congrArg (fun a : P.spec i ⟶ X.right.obj _⦋0⦌ =>
    componentOfVertex X.right.obj (a (P.pt i))) (lift_augmentation X U)

/-- Compatible comparison maps of pointed sets over the index category. -/
def pointedComparisonLegs (X : PointedBase P i) :
    diagram X ⋙ pointedπ₀ ⟶ (Functor.const _).obj ((pointedComponents P i).obj X) where
  app U := (stageπ₀Iso X U).hom
  naturality _ _ a := Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom ((comparisonLegs SSet.π₀Functor X.right).naturality a) x)

/-- The pointed pro-set of components is constant on the pointed set of
components of the base. -/
def etaleTypeπ₀Iso (X : PointedBase P i) :
    (Pro.map pointedπ₀).obj (etaleType X) ≅
      (Pro.const Pointed).obj ((pointedComponents P i).obj X) :=
  @asIso _ _ _ _ (Pro.coconeMap (X := (Pro.map pointedπ₀).obj (etaleType X))
    (pointedComparisonLegs X))
    (@Pro.isIso_coconeMap _ _ ((Pro.map pointedπ₀).obj (etaleType X)) _
      (pointedComparisonLegs X) fun U => inferInstanceAs (IsIso (stageπ₀Iso X U).hom))

/-- Naturality in maps preserving the geometric point. -/
def etaleTypeπ₀NatIso (P : PointFamily.{u}) (i : P.ι) :
    pointedEtaleTopologicalType P i ⋙ Pro.map pointedπ₀ ≅
      pointedComponents P i ⋙ Pro.const Pointed :=
  NatIso.ofComponents etaleTypeπ₀Iso fun {X Y} f =>
    Pro.strict_coconeMap (X := (Pro.map pointedπ₀).obj (etaleType X))
      (Y := (Pro.map pointedπ₀).obj (etaleType Y)) (pointedComparisonLegs X)
      (pointedComparisonLegs Y) (HRR.baseChange P f.right.hom)
      (Functor.whiskerRight (strictMap f).map pointedπ₀) ((pointedComponents P i).map f)
      fun V => Pointed.Hom.ext (funext fun x =>
        ConcreteCategory.congr_hom (stageMap_comparisonLegs (X := X.right) (Y := Y.right)
          SSet.π₀Functor (HRR.pullMap f.right.hom V)) x)

/-- Forgetting the distinguished point recovers the unpointed comparison. -/
theorem etaleTypeπ₀Iso_forget (X : PointedBase P i) :
    (Pro.map (CategoryTheory.forget Pointed)).map (etaleTypeπ₀Iso X).hom =
      (EtaleHomotopy.etaleTypeπ₀Iso X.right).hom := rfl

end PointedBase

end EtaleHomotopy
