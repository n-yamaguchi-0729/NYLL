/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.VertexLevels
public import Nyll.EtaleHomotopy.Relative.NaiveCochains

/-!
# Cochains on the marked vertex hypercover

After pullback of a naive cochain to the ordinary hypercover over the
marked neighborhood, the bounded lifts give a second pullback in all
the prescribed degrees. Its composite is the original refinement map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite AlgebraicTopology
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) (U : RelativeHypercover x f) (F : X.Etaleᵒᵖ ⥤ Ab.{u + 1})

/-- The section cochains on the ordinary hypercover of the marked neighborhood. -/
abbrev vertexCochains : CochainComplex Ab.{u + 1} ℕ :=
  (Hypercover.sectionCochains ((smallEtaleCompose (U.markedBaseMap t)).op ⋙ F)).obj
    (op (U.markedVertexStage t))

/-- Pullback of cochains from the naive diagram to the ordinary hypercover. -/
def naiveToVertexCochains :
    (naiveCochains x f t F).obj (op U) ⟶ U.vertexCochains t F :=
  (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map (Functor.whiskerRight (U.markedToNaive t) F.rightOp)).op

theorem vertexCochains_d (n : ℕ) :
    (U.vertexCochains t F).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map ((U.markedLevels t).δ i).op :=
  Hypercover.sectionCochains_d _ _ _

variable {U} {V : RelativeHypercover x f} (a : V ⟶ U)
  {n : ℕ} (h : SpecialHypercover.DegenerateAt t a.target n)

/-- Pullback through the degreewise lift. -/
def vertexCochainLift :
    (U.vertexCochains t F).X n ⟶ ((naiveCochains x f t F).obj (op V)).X n :=
  F.map (vertexLiftAt t a h).op

@[reassoc]
theorem vertexCochainLift_fac :
    (U.naiveToVertexCochains t F).f n ≫ vertexCochainLift t F a h =
      ((naiveCochains x f t F).map a.op).f n := by
  change F.map ((U.markedToNaive t).app (op ⦋n⦌)).op ≫ F.map (vertexLiftAt t a h).op =
    F.map ((naiveMap t a).levels.app (op ⦋n⦌)).op
  rw [← F.map_comp, ← op_comp, vertexLiftAt_toNaive]

/-- Differentials commute with the lifted maps in the available degrees. -/
@[reassoc]
theorem vertexCochainLift_d (h' : SpecialHypercover.DegenerateAt t a.target (n + 1)) :
    vertexCochainLift t F a h ≫ ((naiveCochains x f t F).obj (op V)).d n (n + 1) =
      (U.vertexCochains t F).d n (n + 1) ≫ vertexCochainLift t F a h' := by
  rw [naiveCochains_d, vertexCochains_d]
  change F.map (vertexLiftAt t a h).op ≫
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map ((V.naiveDiagram t).levels.δ i).op) =
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map ((U.markedLevels t).δ i).op) ≫
      F.map (vertexLiftAt t a h').op
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  apply congrArg (((-1 : ℤ) ^ i.val) • ·)
  change F.map (vertexLiftAt t a h).op ≫ F.map ((V.naiveDiagram t).levels.map
      (SimplexCategory.δ i).op).op =
    F.map ((U.markedLevels t).map (SimplexCategory.δ i).op).op ≫ F.map (vertexLiftAt t a h').op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, vertexLiftAt_naturality]

end EtaleHomotopy.RelativeHypercover
