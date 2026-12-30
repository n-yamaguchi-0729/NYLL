/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.TopologicalType.Diagram
public import Nyll.EtaleHomotopy.Pro.Simplicial.Basic
public import Nyll.EtaleHomotopy.Pro.Refinement

/-!
# The étale topological type functor

Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 4.4. We retain
the strict representative given by rigid pullback. Any other choice of maps of
rigid hypercovers over the same base morphism gives the same pro-morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y Z : P.Base}

/-- The étale topological type of a simplicial scheme with its explicit cofiltered
presentation. -/
def etaleType (X : P.Base) : ProSSet.{u} := Pro.of (HRR.diagram X)

namespace HRR

/-- A choice of comparison maps over one base map automatically gives a morphism
of diagrams. -/
def comparison {f : X.obj ⟶ Y.obj} (a : HRR P Y.obj ⥤ HRR P X.obj)
    (φ : ∀ V, (a.obj V).OverHom V f) : a ⋙ diagram X ⟶ diagram Y where
  app V := stageMap (φ V)
  naturality V V' i := stageMap_naturality (φ V) (φ V') (a.map i) i

/-- Equality of the induced pro-morphisms is independent of the index functors
and comparison data over a fixed morphism of simplicial schemes. -/
theorem strict_eq {f : X.obj ⟶ Y.obj} (a b : HRR P Y.obj ⥤ HRR P X.obj)
    (φ : ∀ V, (a.obj V).OverHom V f) (ψ : ∀ V, (b.obj V).OverHom V f) :
    (Pro.strict a (comparison a φ) : etaleType X ⟶ etaleType Y) =
      Pro.strict b (comparison b ψ) := by
  refine Pro.strict_eq_of_refinement fun V => ?_
  obtain ⟨W, ⟨i⟩, ⟨j⟩⟩ := exists_refinement (a.obj V) (b.obj V)
  refine ⟨W, i, j, ?_⟩
  change (diagram X).map i ≫ stageMap (φ V) = (diagram X).map j ≫ stageMap (ψ V)
  have e : precomp i (φ V) = precomp j (ψ V) := Subsingleton.elim _ _
  exact (stageMap_precomp (X := X) (Y := Y) i (φ V)).symm.trans
    ((congrArg (fun t : W.OverHom V f => stageMap (X := X) (Y := Y) t) e).trans
      (stageMap_precomp (X := X) (Y := Y) j (ψ V)))

end HRR

/-- The strict representative with index functor given by rigid pullback. -/
def etaleTypeStrictMap (f : X ⟶ Y) : Pro.Strict (etaleType X) (etaleType Y) where
  index := HRR.baseChange P f.hom
  map := HRR.comparison (X := X) (Y := Y) (HRR.baseChange P f.hom) (HRR.pullMap f.hom)

/-- The map of pro-simplicial sets determined by a morphism of simplicial schemes. -/
def etaleTypeMap (f : X ⟶ Y) : etaleType X ⟶ etaleType Y :=
  (etaleTypeStrictMap f).toHom

/-- Formula on a specified target hypercover. -/
theorem etaleTypeMap_app (f : X ⟶ Y) (V : HRR P Y.obj) :
    (etaleTypeMap f).app V = (etaleType X).stage (HRR.pull f.hom V)
      (HRR.stageMap (X := X) (Y := Y) (HRR.pullMap f.hom V)) := rfl

/-- Any map of rigid stages over the given base map computes that component of
the pro-morphism. -/
theorem etaleTypeMap_app_of_over {f : X ⟶ Y} {U : HRR P X.obj} {V : HRR P Y.obj}
    (φ : U.OverHom V f.hom) :
    (etaleTypeMap f).app V = (etaleType X).stage U (HRR.stageMap (X := X) (Y := Y) φ) := by
  let i := HRR.toPull φ
  let ψ := HRR.pullMap f.hom V
  have e : HRR.precomp i ψ = φ := Subsingleton.elim _ _
  have h := HRR.stageMap_precomp (X := X) (Y := Y) i ψ
  rw [e] at h
  rw [h]
  exact ((etaleType X).stage_refine i (HRR.stageMap (X := X) (Y := Y) ψ)).symm

/-- Any strict representative over a morphism computes the same map. -/
theorem etaleTypeMap_eq (f : X ⟶ Y) (a : HRR P Y.obj ⥤ HRR P X.obj)
    (φ : ∀ V, (a.obj V).OverHom V f.hom) :
    etaleTypeMap f = Pro.strict a (HRR.comparison a φ) :=
  HRR.strict_eq (X := X) (Y := Y) (f := f.hom) (HRR.baseChange P f.hom) a
    (HRR.pullMap f.hom) φ

@[simp]
theorem etaleTypeMap_id (X : P.Base) : etaleTypeMap (𝟙 X) = 𝟙 (etaleType X) := by
  rw [etaleTypeMap_eq (𝟙 X) (𝟭 _) (fun U => U.toSimplicialRigidHypercover.id)]
  apply Pro.Hom.ext
  intro U
  change (etaleType X).stage U (components.map (𝟙 (HRR.ordinary X U).diagonal)) =
    (etaleType X).stage U (𝟙 _)
  exact congrArg ((etaleType X).stage U) (components.map_id (HRR.ordinary X U).diagonal)

theorem etaleTypeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleTypeMap (f ≫ g) = etaleTypeMap f ≫ etaleTypeMap g := by
  let a := HRR.baseChange P g.hom ⋙ HRR.baseChange P f.hom
  let φ (W : HRR P Z.obj) : (a.obj W).OverHom W (f ≫ g).hom :=
    (HRR.pullMap f.hom (HRR.pull g.hom W)).comp (HRR.pullMap g.hom W)
  rw [etaleTypeMap_eq (f ≫ g) a φ]
  apply Pro.Hom.ext
  intro W
  exact congrArg ((etaleType X).stage (a.obj W))
    (HRR.stageMap_comp (X := X) (Y := Y) (Z := Z)
      (HRR.pullMap f.hom (HRR.pull g.hom W)) (HRR.pullMap g.hom W))

/-- The étale topological type as a functor into pro-simplicial sets. -/
def etaleTopologicalType (P : PointFamily.{u}) : P.Base ⥤ ProSSet.{u} where
  obj := etaleType
  map := etaleTypeMap
  map_id := etaleTypeMap_id
  map_comp := etaleTypeMap_comp

/-- Étale topological types of an entire small diagram, using a sufficient common
family of geometric points. -/
def etaleTypesOfDiagram {J : Type u} [Category* J] (X : J ⥤ SimplicialObject Scheme.{u})
    (h : ∀ j, LocallyNoetherianLevels (X.obj j)) : J ⥤ ProSSet.{u} :=
  PointFamily.liftDiagram X h ⋙ etaleTopologicalType _

end EtaleHomotopy
