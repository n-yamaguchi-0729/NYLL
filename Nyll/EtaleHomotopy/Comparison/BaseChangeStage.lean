/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeLocalComparison
public import Nyll.EtaleHomotopy.Comparison.LocallyConstant
public import Nyll.EtaleHomotopy.Comparison.MapDescent

/-!
# Pullback of stage presentations of locally constant abelian sheaves

The inverse image admits a stage presentation over the pullback of any
given presentation. This computes inverse image of the corresponding
local system and its action on continuous cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

open Comparison EtaleFrame

namespace EtaleFrame

/-- An abelian sheaf with a vertex frame is locally constant. -/
theorem abelianLocallyConstant {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
    (U : SimplicialHypercover X) {F : AbelianSheaf X} {A : Ab.{u + 1}}
    (e : EtaleFrame F.obj U.vertexOpen A) :
    Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X) F where
  exists_cover V := by
    obtain ⟨Z, p, hp, ⟨r⟩⟩ := U.exists_vertex_lift V
    let i := levelInclusion X V.level
    refine ⟨ULift.{u + 1} Unit, fun _ ↦ i.obj Z, fun _ ↦ i.map p, ?_, ?_⟩
    · intro v
      refine ⟨Z, p, ?_, p.left.surjective v⟩
      exact (Sieve.mem_ofArrows_iff _ _ _).mpr
        ⟨ULift.up (), 𝟙 _, (Category.id_comp (i.map p)).symm⟩
    · exact fun _ ↦ ⟨A, ⟨(abelianTrivialization (e.restrict r)).symm⟩⟩

end EtaleFrame

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X) {F : AbelianSheaf X.obj}

namespace StageFrame

variable (e : StageFrame X F)

/-- The presentation pulled back to the rigid inverse image. -/
def pullAbelianFrame : StageFrame Y ((inverseImage f.hom).obj F) where
  stage := HRR.pull f.hom e.stage
  fiber := e.fiber
  frame := pulledVertexFrame f (𝟭 Ab.{u + 1}) e.frame

/-- The local coefficient class of the inverse image is the pullback
along the map of étale types. -/
theorem systemClass_baseChange :
    (e.pullAbelianFrame f).systemClass =
      (ProSSet.systems Ab.{u + 1}).map (etaleTypeMap f).op e.systemClass := by
  refine (congrArg (ProSSet.systemAt (etaleType Y) (HRR.pull f.hom e.stage))
    (vertexSystem_pull f (𝟭 Ab.{u + 1}) e.frame)).trans ?_
  exact (ProSSet.systems_map_strict (etaleType Y) (Y := etaleType X)
    (etaleTypeStrictMap f).index (etaleTypeStrictMap f).map e.stage e.system).symm

/-- Pullback on continuous cohomology followed by identification of
coefficients at the pulled back stage. -/
def localGroupPull (n : ℕ) : e.localGroup n ⟶ (e.pullAbelianFrame f).localGroup n :=
  localCohomologyPull f (𝟭 Ab.{u + 1}) e.system n ≫
    colim.map ((localCoefficientDiagram Y (𝟭 Ab.{u + 1}) (HRR.pull f.hom e.stage) n).map
      (eqToHom (vertexSystem_pull f (𝟭 Ab.{u + 1}) e.frame).symm))

@[reassoc]
theorem localGroupPull_comparison (n : ℕ) :
    e.localGroupPull f n ≫ ((e.pullAbelianFrame f).comparison n).hom =
      (e.comparison n).hom ≫ (cohomologyPullback f.hom n).app F := by
  have : (𝟭 Ab.{u + 1}).PreservesHomology := Functor.preservesHomologyOfExact _
  exact (Category.assoc _ _ _).trans (localCohomologyComparison_pull f (𝟭 Ab.{u + 1}) e.frame n)

end StageFrame

variable [(components.obj X.obj).IsConnected]

/-- Inverse image on locally constant abelian sheaves. -/
def locallyConstantInverseImage : LocallyConstantAbelianSheaf X ⥤ LocallyConstantAbelianSheaf Y :=
  (locallyConstantAbelian Y).lift ((locallyConstantAbelian X).ι ⋙ inverseImage f.hom)
    fun G ↦ abelianLocallyConstant _ (((presentation X G).pullAbelianFrame f).frame)

variable [(components.obj Y.obj).IsConnected]

/-- The local system attached to a locally constant abelian sheaf is
natural in the base, independently of the chosen stage presentations. -/
theorem localSheafSystem_pull [Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X.obj) F]
    [Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology Y.obj) ((inverseImage f.hom).obj F)] :
    localSheafSystem Y ((inverseImage f.hom).obj F) =
      (ProSSet.systems Ab.{u + 1}).map (etaleTypeMap f).op (localSheafSystem X F) := by
  let e := StageFrame.ofAbelianSheaf X F
  let d := StageFrame.ofAbelianSheaf Y ((inverseImage f.hom).obj F)
  exact (d.systemClass_eq (e.pullAbelianFrame f) (Iso.refl _)).trans (e.systemClass_baseChange f)

end EtaleHomotopy
