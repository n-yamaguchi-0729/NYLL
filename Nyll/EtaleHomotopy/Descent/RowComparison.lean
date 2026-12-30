/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementZero
public import Nyll.EtaleHomotopy.Descent.DiagonalExact

/-!
# The row comparison for sections of a hypercover

We use chains in the opposite category to keep the direction of every
simplicial operator unchanged. On taking opposites these are the usual
cosimplicial section cochains.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy.Hypercover

variable {X : Scheme.{u}} (U : Hypercover X) (F : LevelSheaf X)

/-- The augmented row of sections, viewed in the opposite category. -/
def rowAugmentation :
    U.levels ⋙ F.obj.rightOp ⟶
      (SimplicialObject.const _).obj (op ((levelSections X).obj F)) where
  app s := (F.obj.map ((isTerminalIdentity X).from (U.levels.obj s)).op).op
  naturality {s t} a := by
    apply Quiver.Hom.unop_inj
    change _ ≫ F.obj.map (U.levels.map a).op = _ ≫ 𝟙 _
    erw [Category.comp_id, ← F.obj.map_comp]
    exact congrArg (fun k ↦ F.obj.map k.op) ((isTerminalIdentity X).hom_ext _ _)

theorem rowAugmentation_epi : Epi (U.rowAugmentation F) := by
  rw [NatTrans.epi_iff_epi_app]
  intro s
  have h : Epi ((U.rowAugmentation F).app (op ⦋0⦌)) := by
    have := U.mono_sectionAugmentation F
    exact op_epi_of_mono (U.sectionAugmentation F)
  apply epi_of_epi_fac
    (show (U.levels ⋙ F.obj.rightOp).map (SimplexCategory.const s.unop ⦋0⦌ 0).op ≫
        (U.rowAugmentation F).app s = (U.rowAugmentation F).app (op ⦋0⦌) from
      ((U.rowAugmentation F).naturality _).trans (Category.comp_id _))

/-- The constant row on global sections. -/
abbrev constantRow (A : Ab.{u + 1}) : CochainComplex Ab.{u + 1} ℕ :=
  ((alternatingFaceMapComplex _).obj ((SimplicialObject.const _).obj (op A))).unop

theorem constantRow_d (A : Ab.{u + 1}) : (constantRow A).d 0 1 = 0 := by
  change (((alternatingFaceMapComplex _).obj
    ((SimplicialObject.const _).obj (op A))).d 1 0).unop = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
  change (((-1 : ℤ) ^ 0 • (𝟙 (op A))) + (-1 : ℤ) ^ 1 • (𝟙 (op A))).unop = _
  rw [pow_zero, pow_one, one_smul, neg_one_smul, add_neg_cancel, unop_zero]

/-- The augmentation induces an isomorphism in degree zero for every sheaf. -/
theorem rowAugmentation_quasiIsoAt_zero :
    QuasiIsoAt ((alternatingFaceMapComplex _).map (U.rowAugmentation F)) 0 := by
  rw [← HomologicalComplex.quasiIsoAt_unopFunctor_map_iff]
  let A := (levelSections X).obj F
  let L := constantRow A
  let K := (sectionCochains F.obj).obj (op U)
  let f : L ⟶ K := (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map (U.rowAugmentation F)).op
  have : IsIso (L.iCycles 0) := L.isIso_iCycles 0 1 (CochainComplex.next ℕ 0) (constantRow_d A)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (HomologicalComplex.homologyMap f 0)
  have e : HomologicalComplex.homologyMap f 0 =
      L.isoHomologyπ₀.inv ≫ L.iCycles 0 ≫ (U.sectionCochainsZeroIso F).hom := by
    apply (cancel_mono (K.isoHomologyπ₀.inv ≫ K.iCycles 0)).mp
    rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc, HomologicalComplex.cyclesMap_i,
      Category.assoc, Category.assoc]
    erw [sectionCochainsZeroIso_hom]
    rfl
  rw [e]
  infer_instance

/-- The augmented row computes global sections on injective coefficients. -/
theorem rowAugmentation_quasiIso [Injective F] :
    QuasiIso ((alternatingFaceMapComplex _).map (U.rowAugmentation F)) := by
  rw [quasiIso_iff]
  rintro (_ | n)
  · exact U.rowAugmentation_quasiIsoAt_zero F
  · let e := (SimplicialObject.Augmented.ExtraDegeneracy.const
      (op ((levelSections X).obj F))).homotopyEquiv
    apply (quasiIsoAt_iff_exactAt _ _ (U.sectionCochains_exactAt_succ F n).op).mpr
    exact (quasiIsoAt_iff_exactAt' e.hom (n + 1)
      (ChainComplex.exactAt_succ_single_obj _ _)).mp inferInstance

end EtaleHomotopy.Hypercover
