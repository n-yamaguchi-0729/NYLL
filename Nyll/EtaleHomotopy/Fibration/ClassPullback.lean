/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Pullback
public import Nyll.EtaleHomotopy.Fibration.StageInjective

/-!
# Contravariance of the stage classification

A pointed map of the bases together with a compatible map of
hypercovers induces pullback of the trivialized classes. Under stage
monodromy this is precomposition by the map of fundamental groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {G : Type u} [Group G] {X Y Z : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {U : PointedHypercover x} {V : PointedHypercover y}
  {f : X ⟶ Y} (h : x ≫ f.app (op ⦋0⦌) = y) (φ : U.cover.Hom V.cover f)
  (e : U.lift ≫ φ.diagonal.app (op ⦋0⦌) = V.lift)

/-- A compatible map between stages lying over different simplicial schemes. -/
def PointedHypercover.stageMapOver (t : T) : U.stage t ⟶ V.stage t :=
  Under.homMk (components.map φ.diagonal)
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      (congrArg (fun p : T ⟶ V.cover.diagonal _⦋0⦌ ↦ ConnectedComponents.mk (p t)) e)))

namespace PointedFibration

/-- Pull back the isomorphism class of a pointed principal fibration. -/
def pullbackClass (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) : Classes G y → Classes G x :=
  Quotient.map (fun P ↦ P.pullback f h) (fun _ _ e ↦ Isomorphic.pullback f h e)

/-- The identity map does not change a class. -/
theorem pullbackClass_id (q : Classes G x) :
    pullbackClass (𝟙 X) (x := x) (Category.comp_id _) q = q := by
  obtain ⟨P, rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound P.pullback_id

/-- The two possible pullbacks along a composite give the same class. -/
theorem pullbackClass_comp {w : T ⟶ Z _⦋0⦌} (g : Z ⟶ X) (k : w ≫ g.app (op ⦋0⦌) = x)
    (l : w ≫ (g ≫ f).app (op ⦋0⦌) = y) (q : Classes G y) :
    pullbackClass g k (pullbackClass f h q) = pullbackClass (g ≫ f) l q := by
  obtain ⟨P, rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound (P.pullback_comp f h g k l)

/-- A frame on the target gives a frame on the corresponding stage of the source. -/
def Framed.pullback (C : Framed G V) : Framed G U :=
  ⟨C.bundle.pullback f h, C.frame.pullback h φ e U.over⟩

/-- The representation of the pulled back frame is the pullback of the representation. -/
theorem Framed.representation_pullback (C : Framed G V) (t : T) :
    (C.pullback h φ e).representation t = (C.representation t).comp
      (simplicialπ₁.map (PointedHypercover.stageMapOver φ e t)).hom := by
  unfold representation pullback
  rw [Frame.cocycle_pullback]
  exact C.frame.cocycle.representation_pullback _ (map_baseVertex
    (PointedHypercover.stageMapOver φ e t))

variable [PreconnectedSpace T] (t : T)

/-- Pullback preserves the indicated local triviality condition. -/
def pullbackTrivial (q : trivialClasses G V) : trivialClasses G U :=
  ⟨pullbackClass f h q.val, by
    obtain ⟨C, rfl⟩ := Framed.toClass_surjective t q
    exact (C.pullback h φ e).toClass.property⟩

variable [LocallyNoetherianLevels X] [LocallyNoetherianLevels Y]
  [(components.obj X).IsPreconnected] [(components.obj Y).IsPreconnected]

/-- Stage monodromy is natural in pointed maps of bases and their lifted maps of covers. -/
theorem stageRepresentation_pullback (q : trivialClasses G V) :
    stageRepresentation t (pullbackTrivial h φ e t q) = (stageRepresentation t q).comp
      (simplicialπ₁.map (PointedHypercover.stageMapOver φ e t)).hom := by
  obtain ⟨C, rfl⟩ := Framed.toClass_surjective t q
  change stageRepresentation t (Framed.pullback h φ e C).toClass = _
  rw [stageRepresentation_apply, stageRepresentation_apply, Framed.representation_pullback]

end PointedFibration

end EtaleHomotopy
