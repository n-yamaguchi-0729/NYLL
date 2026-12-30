/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeClasses
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Nyll.EtaleHomotopy.Pro.Projection

/-!
# Edge representations of the fundamental pro-group

The homomorphism into a constant group associated to a pointed edge
cocycle is unchanged by refinement. If each stage is connected, two
such homomorphisms are equal precisely when their cocycles are related
by a pointed gauge at some common refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.ProSSet

variable {G H : Type u} [Group G] [Group H]
  (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))

/-- The homomorphism from the fundamental pro-group defined by an edge
cocycle at stage `i`. -/
def edgeRepresentation (i : P.I) (c : EdgeCocycle G (P.diagram.obj i).right) :
    π₁.obj P ⟶ (Pro.const _).obj (GrpCat.of G) :=
  (Pro.toConstEquiv _ _).symm ((π₁.obj P).stage i
    (GrpCat.ofHom (c.representation (baseVertex (P.diagram.obj i)))))

/-- Refinement does not change the induced homomorphism from the fundamental pro-group. -/
theorem edgeRepresentation_refine {i j : P.I} (a : i ⟶ j)
    (c : EdgeCocycle G (P.diagram.obj j).right) :
    edgeRepresentation P i (c.pullback (P.diagram.map a).right) = edgeRepresentation P j c := by
  unfold edgeRepresentation
  rw [c.representation_pullback _ (map_baseVertex (P.diagram.map a))]
  exact congrArg (Pro.toConstEquiv _ _).symm
    ((π₁.obj P).stage_refine a (GrpCat.ofHom (c.representation _)))

/-- Precomposition with a pointed pro-morphism can be computed at any
representative of its component. -/
theorem edgeRepresentation_pullback {Q : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))}
    (f : P ⟶ Q) {i : P.I} {j : Q.I} {a : P.diagram.obj i ⟶ Q.diagram.obj j}
    (h : P.stage i a = f.app j) (c : EdgeCocycle G (Q.diagram.obj j).right) :
    edgeRepresentation P i (c.pullback a.right) = π₁.map f ≫ edgeRepresentation Q j c := by
  apply (Pro.toConstEquiv _ _).injective
  have e : (π₁.obj P).stage i (simplicialπ₁.map a) = (π₁.map f).app j :=
    congrArg (Pro.mapTo simplicialπ₁ P) h
  unfold edgeRepresentation
  rw [Pro.toConstEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    c.representation_pullback _ (map_baseVertex a)]
  exact congrArg ((π₁.obj P).post (GrpCat.ofHom (c.representation _))) e

/-- A change of structure group acts by postcomposition of pro-homomorphisms. -/
theorem edgeRepresentation_map {i : P.I} (c : EdgeCocycle G (P.diagram.obj i).right)
    (φ : G →* H) :
    edgeRepresentation P i (c.map φ) =
      edgeRepresentation P i c ≫ (Pro.const _).map (GrpCat.ofHom φ) := by
  apply (Pro.toConstEquiv _ _).injective
  unfold edgeRepresentation
  rw [Pro.toConstEquiv_comp_const, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    c.representation_map]
  rfl

variable [hP : ∀ i : P.I, (P.diagram.obj i).right.IsPreconnected]

private theorem refined_eq_iff {i j k : P.I} (a : k ⟶ i) (b : k ⟶ j)
    (c : EdgeCocycle G (P.diagram.obj i).right) (d : EdgeCocycle G (P.diagram.obj j).right) :
    (π₁.obj P).diagram.map a ≫ GrpCat.ofHom (c.representation (baseVertex _)) =
      (π₁.obj P).diagram.map b ≫ GrpCat.ofHom (d.representation (baseVertex _)) ↔
      (c.pullback (P.diagram.map a).right).Gauge (d.pullback (P.diagram.map b).right)
        (baseVertex (P.diagram.obj k)) := by
  have := hP k
  rw [← EdgeCocycle.representation_eq_iff,
    c.representation_pullback _ (map_baseVertex (P.diagram.map a)),
    d.representation_pullback _ (map_baseVertex (P.diagram.map b))]
  exact ⟨fun h ↦ congrArg GrpCat.Hom.hom h, fun h ↦ GrpCat.hom_ext h⟩

/-- Equality of representations is detected by a pointed gauge after common refinement. -/
theorem edgeRepresentation_eq_iff {i j : P.I}
    (c : EdgeCocycle G (P.diagram.obj i).right) (d : EdgeCocycle G (P.diagram.obj j).right) :
    edgeRepresentation P i c = edgeRepresentation P j d ↔
      ∃ (k : P.I) (a : k ⟶ i) (b : k ⟶ j),
        (c.pullback (P.diagram.map a).right).Gauge (d.pullback (P.diagram.map b).right)
          (baseVertex (P.diagram.obj k)) := by
  unfold edgeRepresentation
  rw [Equiv.apply_eq_iff_eq]
  refine (π₁.obj P).stage_eq_iff.trans ?_
  exact exists_congr fun _ ↦ exists_congr fun a ↦ exists_congr fun b ↦ refined_eq_iff P a b c d

/-- Cocycles at the same stage can be compared after one refinement map. -/
theorem edgeRepresentation_eq_iff_same {i : P.I}
    (c d : EdgeCocycle G (P.diagram.obj i).right) :
    edgeRepresentation P i c = edgeRepresentation P i d ↔
      ∃ (k : P.I) (a : k ⟶ i),
        (c.pullback (P.diagram.map a).right).Gauge (d.pullback (P.diagram.map a).right)
          (baseVertex (P.diagram.obj k)) := by
  unfold edgeRepresentation
  rw [Equiv.apply_eq_iff_eq]
  refine (π₁.obj P).stage_eq_iff_same.trans ?_
  exact exists_congr fun _ ↦ exists_congr fun a ↦ refined_eq_iff P a a c d

/-- Every homomorphism into a constant group arises from an edge cocycle at one stage. -/
theorem exists_edgeRepresentation (ρ : π₁.obj P ⟶ (Pro.const _).obj (GrpCat.of G)) :
    ∃ i c, edgeRepresentation P i c = ρ := by
  obtain ⟨i, f, hf⟩ := (π₁.obj P).exists_stage (Pro.toConstEquiv _ _ ρ)
  have := hP i
  obtain ⟨c, hc⟩ := EdgeCocycle.representation_surjective (baseVertex (P.diagram.obj i)) f.hom
  refine ⟨i, c, (Pro.toConstEquiv _ _).injective ?_⟩
  unfold edgeRepresentation
  rw [Equiv.apply_symm_apply]
  exact (congrArg ((π₁.obj P).stage i) (GrpCat.hom_ext hc)).trans hf

end EtaleHomotopy.ProSSet
