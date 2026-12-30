/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeColimit

/-!
# Pointed gauge classes and homomorphisms from the fundamental pro-group

For a stagewise connected system, the diagram of pointed gauge classes
is naturally isomorphic to the diagram of homomorphisms into the given
group. Passing to the colimit yields the classification, naturally in
the pro-simplicial set and the group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.ProSSet

open EdgeCocycle

variable (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))
  [hP : ∀ i : P.I, (P.diagram.obj i).right.IsPreconnected]
  (G : Type u) [Group G]

/-- Each pointed stage identifies its gauge classes with homomorphisms. -/
def stageClassesEquiv (i : P.I) :
    ULift.{w} (Classes G (baseVertex (P.diagram.obj i))) ≃
      ULift.{w} ((π₁.obj P).diagram.obj i ⟶ GrpCat.of G) := by
  have := hP i
  let e : (fundamentalGroup (baseVertex (P.diagram.obj i)) →* G) ≃
      ((π₁.obj P).diagram.obj i ⟶ GrpCat.of G) :=
    ⟨GrpCat.ofHom, GrpCat.Hom.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Equiv.ulift.trans ((classesEquiv G _).trans (e.trans Equiv.ulift.symm))

/-- The stage homomorphism diagram viewed over the original index category. -/
abbrev edgeHomDiagram : P.Iᵒᵖ ⥤ Type (max w u) :=
  (π₁.obj P).stageFamily.obj (GrpCat.of G)

/-- The stage equivalences commute with refinement. -/
def edgeClassesDiagramIso :
    P.diagram.op ⋙ classFunctor G ⋙ uliftFunctor.{w} ≅ edgeHomDiagram P G :=
  NatIso.ofComponents (fun i ↦ (stageClassesEquiv P G i.unop).toIso) (by
    intro i j a
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨c, e⟩ := Quotient.exists_rep
      (s := gaugeSetoid G (baseVertex (P.diagram.obj i.unop))) x.down
    obtain rfl : ULift.up (c.toClass (baseVertex (P.diagram.obj i.unop))) = x :=
      congrArg ULift.up e
    exact congrArg ULift.up
      (congrArg GrpCat.ofHom (c.representation_pullback _ (map_baseVertex (P.diagram.map a.unop)))))

/-- The homomorphisms into a fixed group give the colimit of the gauge classes. -/
def edgeClassesIsColimit :
    IsColimit ((Cocone.precompose (edgeClassesDiagramIso P G).hom).obj
      ((π₁.obj P).stageCocone (GrpCat.of G))) :=
  (IsColimit.precomposeHomEquiv (edgeClassesDiagramIso P G) _).symm ((π₁.obj P).stageIsColimit _)

/-- Classification of pointed pro-cocycles by homomorphisms into the constant group. -/
def edgeClassesEquiv :
    (edgeClasses G).obj (op P) ≃ (π₁.obj P ⟶ (Pro.const _).obj (GrpCat.of G)) :=
  (Iso.toEquiv ((colimit.isColimit _).coconePointUniqueUpToIso (edgeClassesIsColimit P G))).trans
    (Pro.toConstEquiv (π₁.obj P) (GrpCat.of G)).symm

variable {G}

/-- On any representative the classification gives the homomorphism
defined by transport around loops in the same stage. -/
theorem edgeClassesEquiv_apply (i : P.I) (c : EdgeCocycle G (P.diagram.obj i).right) :
    edgeClassesEquiv P G (edgeClassAt P i c) = edgeRepresentation P i c := by
  let D := P.diagram.op ⋙ classFunctor G ⋙ uliftFunctor.{w}
  refine congrArg (Pro.toConstEquiv (π₁.obj P) (GrpCat.of G)).symm ?_
  exact congrArg (fun g : D.obj (op i) ⟶ ((π₁.obj P).To (GrpCat.of G) : Type (max w u)) ↦
    g (ULift.up (c.toClass (baseVertex (P.diagram.obj i)))))
    ((colimit.isColimit D).comp_coconePointUniqueUpToIso_hom (edgeClassesIsColimit P G) (op i))

/-- The classification is natural under change of structure group. -/
theorem edgeClassesEquiv_map {H : Type u} [Group H] (φ : G →* H)
    (x : (edgeClasses G).obj (op P)) :
    edgeClassesEquiv P H ((edgeClassesMap φ).app (op P) x) =
      edgeClassesEquiv P G x ≫ (Pro.const _).map (GrpCat.ofHom φ) := by
  obtain ⟨i, c, rfl⟩ := exists_edgeClassAt P x
  rw [edgeClassesMap_apply, edgeClassesEquiv_apply, edgeClassesEquiv_apply, edgeRepresentation_map]

/-- The classification is natural under pullback along pointed pro-morphisms. -/
theorem edgeClassesEquiv_pullback {Q : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))}
    [∀ j : Q.I, (Q.diagram.obj j).right.IsPreconnected] (f : P ⟶ Q)
    (x : (edgeClasses G).obj (op Q)) :
    edgeClassesEquiv P G ((edgeClasses G).map f.op x) =
      π₁.map f ≫ edgeClassesEquiv Q G x := by
  obtain ⟨j, c, rfl⟩ := exists_edgeClassAt Q x
  obtain ⟨i, a, ha⟩ := P.exists_stage (f.app j)
  rw [edgeClasses_map_stage P f ha, edgeClassesEquiv_apply, edgeClassesEquiv_apply]
  exact edgeRepresentation_pullback P f ha c

end EtaleHomotopy.ProSSet
