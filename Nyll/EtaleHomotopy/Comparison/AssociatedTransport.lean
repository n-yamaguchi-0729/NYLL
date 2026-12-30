/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedEdges
public import Nyll.EtaleHomotopy.Comparison.FrameLocalMap
public import Nyll.EtaleHomotopy.Comparison.VertexCocycle

/-!
# Monodromy of the associated sheaf

The system constructed from the associated sheaf transports along
edges by the original group elements. This realizes any system whose
cocycle is realized by a principal fibration.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open SimplicialHypercover EtaleFrame

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U : SimplicialHypercover X} {S : Type u}

namespace EtaleFrame

variable {C D : Type*} [Category* C] [Category* D] (T : D ⥤ C) [T.Full]
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {A : D} (e : EtaleFrame F U.vertexOpen (T.obj A))

/-- Transport from either endpoint into the fiber over an edge. -/
theorem eval_endpoint (i : Fin 2) (z : (components.obj U.diagonal) _⦋1⦌) :
    e.eval (PrincipalFibration.Associated.edgeEndpoint U i) z ≫
      T.map (frameTransport U T e (SimplexCategory.δ i).op z) =
        e.eval (U.firstVertexMap (op ⦋1⦌)) z := by
  have h := eval_transport_test U T e (SimplexCategory.δ i).op (𝟙 _) z
  have h₀ : U.firstVertexMap (op ⦋0⦌) = 𝟙 U.vertexOpen := by
    unfold firstVertexMap
    rw [PrincipalDescent.first_zero]
    exact ((diagonalOpens X).obj U).map_id _
  erw [h₀, Category.comp_id, Category.id_comp, Category.id_comp, EtaleOpen.id_left,
    schemeComponents.map_id] at h
  exact h

open PrincipalFibration.Associated

/-- Compute the edge transport by comparing the two vertex evaluations. -/
theorem along_of_eval [T.Faithful] {x y : (components.obj U.diagonal) _⦋0⦌}
    (a : (components.obj U.diagonal).Edge x y) (m : A ⟶ A)
    (h : e.eval (edgeEndpoint U 1) a.edge ≫ T.map m = e.eval (edgeEndpoint U 0) a.edge) :
    ((frameSystem U T e).along a).hom = m := by
  let L := frameSystem U T e
  have : IsIso (L.transport (SimplexCategory.δ 0) a.tgt_eq) :=
    (L.transportIso _ a.tgt_eq).isIso_hom
  apply (cancel_mono (L.transport (SimplexCategory.δ 0) a.tgt_eq)).mp
  rw [LocalSystem.along_hom_transport]
  change frameTransport U T e (SimplexCategory.δ 1).op a.edge =
    m ≫ frameTransport U T e (SimplexCategory.δ 0).op a.edge
  apply T.map_injective
  let z : ConnectedComponents (U.diagonalOpen (op ⦋1⦌)).left := a.edge
  apply (cancel_epi (e.eval (edgeEndpoint U 1) z)).mp
  erw [eval_endpoint T e, T.map_comp, ← Category.assoc, h, eval_endpoint]

end EtaleFrame

namespace PrincipalFibration

open EtaleHomotopy.PrincipalFibration.Associated

variable {G : Type u} [Group G] (P : PrincipalFibration G X) (ρ : G →* Aut S)
  (e : P.descent.Frame U.augmentation)

/-- The local coefficient system of the associated sheaf. -/
abbrev associatedSystem : LocalSystem (components.obj U.diagonal) (Type u) :=
  frameSystem U uliftFunctor.{u + 1, u} (P.associatedFrame ρ e)

theorem eval_cocycle (z : (components.obj U.diagonal) _⦋1⦌) :
    (P.associatedFrame ρ e).eval (edgeEndpoint U 1) z ≫
        uliftFunctor.{u + 1, u}.map (ρ (e.cocycle.c z)).asIso.hom =
      (P.associatedFrame ρ e).eval (edgeEndpoint U 0) z := by
  obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe (α := U.diagonal _⦋1⦌) z
  apply ConcreteCategory.hom_ext
  intro v
  exact congrArg ULift.up (edgeLabelInChart P ρ e v t)

/-- The monodromy of the associated sheaf is the principal transport acting on the fiber. -/
theorem associatedSystem_along {x y : (components.obj U.diagonal) _⦋0⦌}
    (a : (components.obj U.diagonal).Edge x y) :
    ((P.associatedSystem ρ e).along a).hom = (ρ (e.cocycle.c a.edge)).asIso.hom :=
  along_of_eval uliftFunctor.{u + 1, u} (P.associatedFrame ρ e) a _ (P.eval_cocycle ρ e a.edge)

variable (Q : PrincipalFibration (Aut S) X) (bQ : Q.descent.Frame U.augmentation)

/-- The realization of a vertex cocycle induces the required isomorphism. -/
def associatedSystemIso (L : LocalSystem (components.obj U.diagonal) (Type u))
    (b : ∀ x : (components.obj U.diagonal) _⦋0⦌, L.fiber x ≅ S)
    (h : bQ.cocycle = L.vertexCocycle b) : L ≅ Q.associatedSystem (MonoidHom.id _) bQ :=
  LocalSystem.isoOfAlong b (by
    intro x y a
    erw [associatedSystem_along, h]
    exact (L.vertexCocycle_along b a).symm)

end PrincipalFibration

end EtaleHomotopy
