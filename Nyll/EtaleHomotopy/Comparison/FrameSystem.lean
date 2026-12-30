/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.Frame
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialOpens
public import Nyll.EtaleHomotopy.Fibration.FirstVertex
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Transport

/-!
# The local system induced by an étale trivialization

Trivialize on the vertex open of a simplicial hypercover. In every
simplicial degree, use its first vertex to evaluate the sheaf. The two
trivializations associated to a simplicial operator give an isomorphism
between fibers. Composition follows by testing on sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)

namespace SimplicialHypercover

/-- The diagonal open at a specified simplicial degree. -/
abbrev diagonalOpen (s : SimplexCategoryᵒᵖ) : EtaleOpen X :=
  ((diagonalOpens X).obj U).obj s

/-- The vertex open in bidegree zero. -/
abbrev vertexOpen : EtaleOpen X := U.diagonalOpen (op ⦋0⦌)

/-- Projection to the first vertex. -/
def firstVertexMap (s : SimplexCategoryᵒᵖ) : U.diagonalOpen s ⟶ U.vertexOpen :=
  ((diagonalOpens X).obj U).map (PrincipalDescent.first s)

end SimplicialHypercover

namespace EtaleFrame

open SimplicialHypercover

variable {C D : Type*} [Category* C] [Category* D] (T : D ⥤ C) [T.Full] [T.Faithful]
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {A : D} (e : EtaleFrame F U.vertexOpen (T.obj A))
  {s t r : SimplexCategoryᵒᵖ} [LocallyNoetherianLevels X]

/-- Change of trivialization between the first vertex and that selected
by the simplicial operator. -/
def frameTransport (a : s ⟶ t) (x : (components.obj U.diagonal).obj s) : A ⟶ A :=
  T.preimage (e.transition e (((diagonalOpens X).obj U).map a ≫ U.firstVertexMap t)
    (U.firstVertexMap s) x).hom

instance (a : s ⟶ t) (x : (components.obj U.diagonal).obj s) :
    IsIso (frameTransport U T e a x) := by
  have : IsIso (T.map (frameTransport U T e a x)) := by
    unfold frameTransport
    rw [Functor.map_preimage]
    infer_instance
  exact isIso_of_reflects_iso _ T

omit [T.Faithful] in
/-- Transport is determined by the way restriction acts on section values. -/
@[reassoc]
theorem eval_frameTransport (a : s ⟶ t)
    {x : (components.obj U.diagonal).obj s} {y : (components.obj U.diagonal).obj t}
    (h : (components.obj U.diagonal).map a x = y) :
    e.eval (U.firstVertexMap t) y ≫ T.map (frameTransport U T e a x) =
      F.map (((diagonalOpens X).obj U).map a).op ≫ e.eval (U.firstVertexMap s) x := by
  subst y
  let g := ((diagonalOpens X).obj U).map a
  change e.eval (U.firstVertexMap t) (schemeComponents.map g.left x) ≫ _ = _
  unfold frameTransport
  erw [← e.naturality g, Category.assoc, Functor.map_preimage, eval_transition]

theorem frameTransport_id (x : (components.obj U.diagonal).obj s) :
    frameTransport U T e (𝟙 s) x = 𝟙 A := by
  have h : (components.obj U.diagonal).map (𝟙 s) x = x := by
    rw [(components.obj U.diagonal).map_id]
    rfl
  apply T.map_injective
  let y : ConnectedComponents (U.diagonalOpen s).left := x
  apply (cancel_epi (e.eval (U.firstVertexMap s) y)).mp
  erw [eval_frameTransport U T e _ h, T.map_id,
    ((diagonalOpens X).obj U).map_id, op_id, F.map_id,
    Category.comp_id, Category.id_comp]

theorem frameTransport_comp (a : s ⟶ t) (b : t ⟶ r)
    {x : (components.obj U.diagonal).obj s} {y : (components.obj U.diagonal).obj t}
    {z : (components.obj U.diagonal).obj r} (h : (components.obj U.diagonal).map a x = y)
    (k : (components.obj U.diagonal).map b y = z)
    (l : (components.obj U.diagonal).map (a ≫ b) x = z) :
    frameTransport U T e (a ≫ b) x = frameTransport U T e b y ≫ frameTransport U T e a x := by
  apply T.map_injective
  let v : ConnectedComponents (U.diagonalOpen r).left := z
  apply (cancel_epi (e.eval (U.firstVertexMap r) v)).mp
  erw [eval_frameTransport U T e _ l, T.map_comp, eval_frameTransport_assoc U T e _ k,
    eval_frameTransport U T e _ h, ((diagonalOpens X).obj U).map_comp a b,
    op_comp, F.map_comp, Category.assoc]
  rfl

/-- The local coefficient system corresponding to a sheaf trivialized over
the vertices of the given simplicial hypercover. -/
def frameSystem : LocalSystem (components.obj U.diagonal) D :=
  ⟨{ obj _ := A
     map {_ y} f := frameTransport U T e f.unop.hom y.unop.val
     map_id x := frameTransport_id U T e x.unop.val
     map_comp f g := frameTransport_comp U T e g.unop.hom f.unop.hom
       g.unop.map_val f.unop.map_val (f ≫ g).unop.map_val },
    fun {_ y} f ↦ inferInstanceAs (IsIso (frameTransport U T e f.unop.hom y.unop.val))⟩

end EtaleFrame

end EtaleHomotopy
