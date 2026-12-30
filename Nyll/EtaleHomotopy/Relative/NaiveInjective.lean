/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.VertexCochains
public import Nyll.EtaleHomotopy.Relative.CochainFactor
public import Nyll.EtaleHomotopy.Descent.RefinementAcyclic

/-!
# Injective acyclicity for naive fiber cohomology

For injective coefficients, a single refinement of the target kills
all classes of a fixed positive degree. The factorization through
the marked vertex hypercover only involves the two degrees adjacent
to the desired boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open Stacks.EtaleCohomology (etaleRestriction)

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) (U : RelativeHypercover x f) (I : LevelSheaf X) [Injective I] (n : ℕ)

/-- Cocycles of positive degree on the marked vertex hypercover lift to cochains
of the preceding degree. -/
theorem vertexCochains_lift (R : Ab.{u + 1}) (z : R ⟶ (U.vertexCochains t I.obj).X (n + 1))
    (hz : z ≫ (U.vertexCochains t I.obj).d (n + 1) (n + 2) = 0) :
    ∃ y : R ⟶ (U.vertexCochains t I.obj).X n,
      y ≫ (U.vertexCochains t I.obj).d n (n + 1) = z := by
  let J := (etaleRestriction.{u, u + 1} (U.markedBaseMap t)).obj I
  have : Injective J := (etaleRestriction.{u, u + 1} (U.markedBaseMap t)).injective_obj I
  exact (U.markedVertexStage t).sectionCochains_lift J n z hz

/-- A refinement degenerate in the indicated degree on marked target components
kills the induced map on positive cohomology. -/
theorem naive_homologyMap_eq_zero {V : RelativeHypercover x f} (a : V ⟶ U)
    (h : SpecialHypercover.DegenerateAt t a.target (n + 1)) :
    homologyMap ((naiveCochains x f t I.obj).map a.op) (n + 1) = 0 :=
  homologyMap_eq_zero_of_degree_factor n _ (U.naiveToVertexCochains t I.obj)
    (vertexCochainLift t I.obj a h.pred) (vertexCochainLift t I.obj a h)
    (vertexCochainLift_fac t I.obj a h) (vertexCochainLift_d t I.obj a h.pred h)
    (U.vertexCochains_lift t I n)

variable [PreconnectedSpace T]

/-- A single refinement suffices for every cohomology class of this degree. -/
theorem exists_naive_homologyMap_eq_zero :
    ∃ (V : RelativeHypercover x f) (a : V ⟶ U),
      homologyMap ((naiveCochains x f t I.obj).map a.op) (n + 1) = 0 := by
  obtain ⟨V, b, h⟩ := U.target.exists_degenerate_refinement t (n + 1)
  exact ⟨U.refineTarget b, U.targetMap b, U.naive_homologyMap_eq_zero t I n _ (h _ le_rfl)⟩

variable (x f)

/-- Filtered colimit of the positive cohomology vanishes on injectives. -/
theorem naivePresheafDelta_isZero :
    IsZero (((naivePresheafDelta x f t).functor (n + 1)).obj I.obj) := by
  let H := (naiveRefinementComplex x f t).cohomology (n + 1) I.obj
  change IsZero (colimit H)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext (F := H)
  intro i
  obtain ⟨V, a, h⟩ := i.unop.as.exists_naive_homologyMap_eq_zero t I n
  let b := (RelativeHR.quotient x f).map a
  have e : H.map b.op = 0 := h
  have w := colimit.w H b.op
  rw [e, zero_comp] at w
  exact (Category.comp_id _).trans (w.symm.trans (comp_zero).symm)

end EtaleHomotopy.RelativeHypercover
