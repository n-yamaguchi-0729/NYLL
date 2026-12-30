/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ComponentFan
public import Nyll.EtaleHomotopy.Comparison.Frame

/-!
# Trivializations on the component opens

Frames with the same model on the connected components of an open
assemble into a single frame on the entire open. The construction uses
the sheaf condition and is natural even for maps changing the degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.EtaleFrame

open EtaleOpen

variable {X : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {W V T : EtaleOpen X} {A B : C}
  (e : EtaleFrame F W A)

/-- Replace the model of a trivialization by an isomorphic object. -/
def changeFiber (f : A ≅ B) : EtaleFrame F W B where
  eval p x := e.eval p x ≫ f.hom
  isLimit {V} p :=
    let a : Discrete.functor (fun _ : ConnectedComponents V.left ↦ A) ≅
        Discrete.functor (fun _ : ConnectedComponents V.left ↦ B) := Discrete.natIso (fun _ ↦ f)
    (IsLimit.postcomposeHomEquiv a (Fan.mk _ (e.eval p))).symm (e.isLimit p)
  naturality g p x := e.naturality_assoc g p x _

/-- On a connected test object evaluation is an isomorphism. -/
def connectedEvalIso (p : V ⟶ W) [ConnectedSpace V.left] : F.obj (op V) ≅ A where
  hom := e.eval p (Classical.choice inferInstance)
  inv := e.const p
  hom_inv_id := by
    refine e.hom_ext p fun x ↦ ?_
    rw [Category.assoc, e.const_eval, Category.comp_id, Category.id_comp]
    exact congrArg (e.eval p) (Subsingleton.elim _ _)
  inv_hom_id := e.const_eval p _

variable [LocallyNoetherianLevels X] {G : Sheaf (etaleTopology X) C}
  (d : ∀ x, EtaleFrame G.obj (W.part x) A)

/-- On each component of a test object use the frame indexed by the
corresponding component of the target. -/
def partEvalIso (p : V ⟶ W) (x : ConnectedComponents V.left) :
    G.obj.obj (op (V.part x)) ≅ A :=
  (d (schemeComponents.map p.left x)).connectedEvalIso (partMap p (x := x) rfl)

theorem partEvalIso_eq (p : V ⟶ W) {x : ConnectedComponents V.left}
    {y : ConnectedComponents W.left} (h : schemeComponents.map p.left x = y) :
    partEvalIso d p x = (d y).connectedEvalIso (partMap p h) := by
  subst y
  rfl

theorem partEvalIso_naturality (g : T ⟶ V) (p : V ⟶ W) (x : ConnectedComponents T.left) :
    G.obj.map (partMap g (x := x) rfl).op ≫ (partEvalIso d (g ≫ p) x).hom =
      (partEvalIso d p (schemeComponents.map g.left x)).hom := by
  let y : ConnectedComponents V.left := schemeComponents.map g.left x
  let z : ConnectedComponents W.left := schemeComponents.map p.left y
  have h : schemeComponents.map (g ≫ p).left x = z := by
    rw [comp_left, schemeComponents.map_comp]
    rfl
  have k : partMap (g ≫ p) h = partMap g (x := x) rfl ≫ partMap p (x := y) rfl := by
    apply (cancel_mono (W.partι z)).mp
    erw [Category.assoc, partMap_partι, partMap_partι, partMap_partι_assoc]
  rw [partEvalIso_eq d _ h, k]
  change G.obj.map _ ≫ (d z).eval _ _ = (d z).eval (partMap p (x := y) rfl) _
  erw [(d z).naturality]
  exact congrArg ((d z).eval _) (Subsingleton.elim (α := ConnectedComponents (V.part y).left) _ _)

/-- A family of trivializations with one common model glues over the
disjoint covering by connected components. -/
def ofParts : EtaleFrame G.obj W A where
  eval {V} p x := G.obj.map (V.partι x).op ≫ (partEvalIso d p x).hom
  isLimit {V} p := V.partFanIsLimit G (A := fun _ ↦ A) (partEvalIso d p)
  naturality {T V} g p x := by
    erw [← Category.assoc, ← G.obj.map_comp, ← op_comp, ← partMap_partι g (x := x) rfl,
      op_comp, G.obj.map_comp, Category.assoc, partEvalIso_naturality]

end EtaleHomotopy.EtaleFrame
