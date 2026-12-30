/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameCover
public import Nyll.EtaleHomotopy.Comparison.FrameConnected
public import Nyll.EtaleHomotopy.Comparison.FrameClass

/-!
# Presentations of locally constant sheaves

A locally constant sheaf on a connected simplicial scheme can be
presented by a trivialization at a rigid stage. It determines a
well-defined class of local systems on the étale topological type.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy

open EtaleFrame

variable {P : PointFamily.{u}} (X : P.Base) {C : Type*} [Category* C]

/-- A presentation of a sheaf by a single trivialization on a rigid stage. -/
structure StageFrame (F : Sheaf (etaleTopology X.obj) C) where
  /-- A rigid hypercover of the base. -/
  stage : HRR P X.obj
  /-- The model for the fibers. -/
  fiber : C
  /-- A trivialization on the open of vertices of the hypercover. -/
  frame : EtaleFrame F.obj (HRR.ordinary X stage).vertexOpen fiber

namespace StageFrame

variable {X} {F G : Sheaf (etaleTopology X.obj) C} (e : StageFrame X F)

/-- Restrict a presentation along a morphism of rigid stages. -/
def refine {U : HRR P X.obj} (i : U ⟶ e.stage) : StageFrame X F where
  stage := U
  fiber := e.fiber
  frame := e.frame.refineFrame ((HRR.forget X).map i)

/-- The coefficient system on the chosen stage. -/
abbrev system : LocalSystem ((HRR.diagram X).obj e.stage) C :=
  vertexSystem X (𝟭 C) e.frame

/-- The local system on the étale type determined by a stage presentation. -/
def systemClass : (ProSSet.systems C).obj (op (etaleType X)) :=
  frameSystemClass X (𝟭 C) e.frame

theorem system_refine {U : HRR P X.obj} (i : U ⟶ e.stage) :
    (e.refine i).system = e.system.pullback ((HRR.diagram X).map i) :=
  vertexSystem_pullback X (𝟭 C) e.frame i

theorem systemClass_eq (d : StageFrame X G) (f : F ≅ G) :
    e.systemClass = d.systemClass :=
  frameSystemClass_eq X (𝟭 C) e.frame d.frame ((sheafToPresheaf _ _).mapIso f)

variable (X) [(components.obj X.obj).IsConnected]

/-- A presentation can be chosen over any specified rigid stage. -/
theorem exists_over [∀ W : EtaleOpen X.obj, HasWeakSheafify ((etaleTopology X.obj).over W) C]
    (F : Sheaf (etaleTopology X.obj) C)
    [Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X.obj) F]
    (makeFrame : ∀ (W : EtaleOpen X.obj) (A : C),
      (((etaleTopology X.obj).overPullback C W).obj F ≅
        (constantSheaf ((etaleTopology X.obj).over W) C).obj A) → EtaleFrame F.obj W A)
    (U : HRR P X.obj) :
    ∃ e : StageFrame X F, Nonempty (e.stage ⟶ U) := by
  obtain ⟨V, i, h⟩ := exists_vertex_part_frames X F U makeFrame
  obtain ⟨A, ⟨d⟩⟩ := exists_vertexFrame (HRR.ordinary X V) h
  exact ⟨⟨V, A, d⟩, ⟨i⟩⟩

/-- A locally constant abelian sheaf on a connected simplicial scheme
admits a presentation on a rigid stage. -/
def ofAbelianSheaf (F : AbelianSheaf X.obj)
    [Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X.obj) F] : StageFrame X F :=
  (exists_over X F (fun _ _ t ↦ ofAbelianTrivialization t)
    (IsCofiltered.nonempty (C := HRR P X.obj)).some).choose

end StageFrame

/-- The corresponding local system of a locally constant abelian sheaf. -/
def localSheafSystem [(components.obj X.obj).IsConnected] (F : AbelianSheaf X.obj)
    [Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X.obj) F] :
    (ProSSet.systems Ab.{u + 1}).obj (op (etaleType X)) :=
  (StageFrame.ofAbelianSheaf X F).systemClass

end EtaleHomotopy
