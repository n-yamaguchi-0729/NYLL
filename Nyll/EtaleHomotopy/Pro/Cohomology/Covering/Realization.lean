/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Colimit
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Separation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.SingularColimit

/-!
# Integral homology of coverings and singular realization

For every cartesian covering of the singular set of a realization,
restriction to the original simplicial set gives an integral homology
equivalence on the total spaces. We attach the nondegenerate simplices
one dimension at a time and pass to the sequential colimit.
-/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

open Cell Excision

namespace RealizationComparison

/-- The comparison is invariant under simplicial isomorphism. -/
theorem of_iso {X Y : SSet.{u}} (e : X ≅ Y) (h : RealizationComparison X) :
    RealizationComparison Y := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  have eq : sSetTopAdj.unit.app Y = e.inv ≫ sSetTopAdj.unit.app X ≫ T.map e.hom := by
    rw [show sSetTopAdj.unit.app X ≫ T.map e.hom = e.hom ≫ sSetTopAdj.unit.app Y from
      (sSetTopAdj.unit.naturality e.hom).symm, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  unfold RealizationComparison
  rw [eq]
  exact (IntegralEquivalence.of_isIso _).comp
    (IntegralEquivalence.comp h (IntegralEquivalence.of_isIso _))

/-- The comparison on a simplex follows from an explicit simplicial homotopy inverse. -/
theorem simplex (n : ℕ) : RealizationComparison (Δ[n] : SSet.{u}) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let p := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let T := SSet.toTop ⋙ TopCat.toSSet
  let η : 𝟭 _ ⟶ T := sSetTopAdj.unit
  have : IsIso (η.app (Δ[0] : SSet.{u})) := isIso_realizationUnit_point
  let g := T.map p ≫ inv (η.app (Δ[0] : SSet.{u})) ≫ i
  have h : SSet.Homotopy (η.app (Δ[n] : SSet.{u}) ≫ g) (𝟙 _) := by
    dsimp only [g]
    rw [← Category.assoc, ← η.naturality p, Category.assoc, IsIso.hom_inv_id_assoc]
    exact standardSimplexContraction n
  have k : SSet.Homotopy (g ≫ η.app (Δ[n] : SSet.{u})) (𝟙 _) := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc,
      show i ≫ η.app (Δ[n] : SSet.{u}) = η.app (Δ[0] : SSet.{u}) ≫ T.map i from η.naturality i,
      IsIso.inv_hom_id_assoc, ← T.map_comp, ← T.map_id]
    exact (realizeSimplicialHomotopy (standardSimplexContraction n)).toSSet
  exact IntegralEquivalence.of_inverse h k

/-- The comparison for disjoint unions of copies. -/
theorem copies {A : SSet.{u}} (hA : RealizationComparison A) (I : Type u) :
    RealizationComparison (Cell.sum I A) :=
  of_colimit (coproductIsCoproduct (fun _ : I ↦ A)) (realizedSingularIsColimit I A)
    (fun _ ↦ hA)

/-- The unit at the empty stage is an isomorphism. -/
theorem stage_zero (X : SSet.{u}) : RealizationComparison (stage X 0) := by
  have : IsIso (sSetTopAdj.unit.app (stage X 0)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun x ↦ (empty_stage_zero X m).false x |>.elim, ?_⟩
    intro y
    exact (empty_realization_zero X).false
      (TopCat.toSSetObjEquiv _ _ y (Convexity.StdSimplex.single 0)) |>.elim
  exact IntegralEquivalence.of_isIso _

/-- Realization comparison over coverings for every skeleton. -/
theorem stage_comparison (n : ℕ) (X : SSet.{u}) : RealizationComparison (stage X n) := by
  induction n generalizing X with
  | zero => exact stage_zero X
  | succ n ih =>
    have hb : RealizationComparison (∂Δ[n] : SSet.{u}) :=
      of_iso (stageIso _ n) (ih _)
    have := (relativeCellComplexOfMono.isPullback (emptyIn X) n).mono_snd_of_mono
    exact of_attachment (relativeCellComplexOfMono.isPushout (emptyIn X) n).flip
      (attachingDeformation X n) (hb.copies _) ((simplex n).copies _) (ih X)

end RealizationComparison

/-- The unit of singular realization induces a homology equivalence
over every cartesian simplicial covering. -/
theorem realizationComparison (X : SSet.{u}) : RealizationComparison X := by
  have : ∀ n, T1Space (((filtration X) ⋙ SSet.toTop).obj n) := stage_t1 X
  refine RealizationComparison.of_colimit (relativeCellComplex X).isColimit ?_
    (fun n ↦ RealizationComparison.stage_comparison n X)
  exact Sequential.singularIsColimit
    (isColimitOfPreserves SSet.toTop (relativeCellComplex X).isColimit) (step_closed X)

/-- The integral chain map from a chosen pullback to the original covering is
a quasi-isomorphism. -/
theorem quasiIso_realizationUnit {P Q X : SSet.{u}} {p : P ⟶ TopCat.toSSet.obj |X|}
    (hp : CartesianCover p) {f : Q ⟶ P} {q : Q ⟶ X}
    (sq : IsPullback f q p (sSetTopAdj.unit.app X)) : QuasiIso (integralChains.map f) :=
  realizationComparison X hp sq

end EtaleHomotopy.CartesianCover
