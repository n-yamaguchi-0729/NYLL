/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Attachment
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Sequential
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.SingularColimit

/-!
# Realization and the singular complex are weakly inverse

Each finite skeletal stage satisfies the comparison by attaching
coproducts of standard simplices. Sequential gluing then proves that
the realization of the unit is a genuine homotopy equivalence, without
any finiteness or fibrancy hypothesis on the simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Cell

namespace CW.Comparison

/-- The unit at the empty stage is invertible. -/
theorem stage_zero (X : SSet.{u}) : Comparison (stage X 0) := by
  have : IsIso (sSetTopAdj.unit.app (stage X 0)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun x ↦ (empty_stage_zero X m).false x |>.elim, ?_⟩
    intro y
    exact (empty_realization_zero X).false
      (TopCat.toSSetObjEquiv _ _ y (Convexity.StdSimplex.single 0)) |>.elim
  exact simplicialWeakEquivalence_of_isIso _

/-- The unit comparison for every skeletal stage. -/
theorem stage_comparison (n : ℕ) (X : SSet.{u}) : Comparison (stage X n) := by
  induction n generalizing X with
  | zero => exact stage_zero X
  | succ n ih =>
    have hb : Comparison (∂Δ[n] : SSet.{u}) := of_iso (stageIso _ n) (ih _)
    have := (relativeCellComplexOfMono.isPullback (emptyIn X) n).mono_snd_of_mono
    exact of_attachment (relativeCellComplexOfMono.isPushout (emptyIn X) n).flip
      (attachingDeformation X n) (hb.copies _) ((simplex n).copies _) (ih X)

/-- Passage to sequential colimits along simplicial inclusions when the
singular complex preserves the realized colimit. -/
theorem of_colimit {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hd : IsColimit ((SSet.toTop ⋙ TopCat.toSSet).mapCocone c))
    (hF : ∀ n, Mono (CW.step F n)) (h : ∀ n, Comparison (F.obj n)) : Comparison c.pt := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  let a : F ⟶ F ⋙ T := Functor.whiskerLeft F sSetTopAdj.unit
  have hG (n : ℕ) : Mono (CW.step (F ⋙ T) n) := by
    have : Mono (SSet.toTop.map (CW.step F n)) :=
      (TopCat.mono_iff_injective _).mpr (closed (CW.step F n)).injective
    exact inferInstanceAs (Mono (TopCat.toSSet.map (SSet.toTop.map (CW.step F n))))
  refine sequential (isColimitOfPreserves SSet.toTop hc) (isColimitOfPreserves SSet.toTop hd)
    hF hG (Functor.whiskerRight a SSet.toTop) h (SSet.toTop.map (sSetTopAdj.unit.app c.pt)) ?_
  intro n
  exact (SSet.toTop.map_comp _ _).symm.trans ((SSet.toTop.congr_map
    (sSetTopAdj.unit.naturality (c.ι.app n))).trans (SSet.toTop.map_comp _ _))

end CW.Comparison

/-- The unit `X ⟶ Sing |X|` is a weak equivalence of simplicial sets. -/
theorem simplicialWeakEquivalence_realizationUnit (X : SSet.{u}) :
    simplicialWeakEquivalences (sSetTopAdj.unit.app X) := by
  have : ∀ n, T1Space (((filtration X) ⋙ SSet.toTop).obj n) := stage_t1 X
  refine CW.Comparison.of_colimit (relativeCellComplex X).isColimit ?_
    (fun n ↦ Subcomplex.mono_homOfLE ((skeletonOfMono (emptyIn X)).monotone
      (Nat.le_succ n)))
    (fun n ↦ CW.Comparison.stage_comparison n X)
  exact Sequential.singularIsColimit
    (isColimitOfPreserves SSet.toTop (relativeCellComplex X).isColimit) (step_closed X)

/-- Evaluation of the singular realization is a homotopy equivalence
on spaces arising by geometric realization. -/
theorem homotopyEquivalence_realizationCounit (X : SSet.{u}) :
    CW.EquivMap (sSetTopAdj.counit.app |X|).hom := by
  apply CW.EquivMap.cancel_right (f := (SSet.toTop.map (sSetTopAdj.unit.app X)).hom)
    (simplicialWeakEquivalence_realizationUnit X)
  change CW.EquivMap (SSet.toTop.map (sSetTopAdj.unit.app X) ≫ sSetTopAdj.counit.app |X|).hom
  have h : SSet.toTop.map (sSetTopAdj.unit.app X) ≫ sSetTopAdj.counit.app |X| = 𝟙 |X| :=
    sSetTopAdj.left_triangle_components X
  rw [h]
  exact CW.EquivMap.id

end EtaleHomotopy
