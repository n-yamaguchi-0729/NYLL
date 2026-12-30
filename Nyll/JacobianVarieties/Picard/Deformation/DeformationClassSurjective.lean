/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.LinearCombination
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnIsUnit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsFrameOnPullbackStage
public import Nyll.JacobianVarieties.Picard.LineBundles.ModulesInvertibleIsoUnit
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleModuleFrameCriterion

/-! Surjectivity of the deformation class map. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory

/-- A transition equal to one identifies the bundle with the unit. -/
private theorem trivial_transition {X : Scheme.{u}} (V : X.TwoAffineOpenCover)
    {M : X.Modules} {a : Γ(M, V.U0)} {b : Γ(M, V.U1)}
    (ha : Scheme.Modules.IsFrameOn a V.U0) (hb : Scheme.Modules.IsFrameOn b V.U1)
    (glue : M.presheaf.map (homOfLE inf_le_right).op b =
      (1 : Γ(X, V.U0 ⊓ V.U1)) • M.presheaf.map (homOfLE inf_le_left).op a) :
    Nonempty (M ≅ 𝟙_ X.Modules) := by
  rw [one_smul] at glue
  refine Scheme.Modules.IsFrameOn.nonempty_iso_tensorUnit_of_map_eq_mul V.sup_eq_top ha hb
    1 ?_ 1 1 isUnit_one isUnit_one ?_
  · rw [one_smul, glue]
  · rw [map_one, map_one, one_mul]

/-- Triviality on the marked section follows by reducing the restriction square. -/
private theorem pin_reduction {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (ε : SchemeHomOver (𝟙 _) c) (A : Type u) [CommRing A] [Algebra R A]
    (M : (pullback c (specMap R (DualNumber A))).Modules) (line : Scheme.Modules.IsInvertible M)
    (reduced : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c
      (dualNumberReductionOver R A))).obj
      M ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (rigSection c (specMap R
      (DualNumber A)) ε)).obj M ≅ 𝟙_ _) := by
  apply Scheme.Modules.IsInvertible.nonempty_iso_unit_of_dualNumber_of_reduction A _
    (line.pullback _)
  obtain ⟨e⟩ := reduced
  let p := rigSection c (specMap R A) ε
  exact ⟨Stacks.Cech.pullbackSquareIso _ _ _ _
    (rigSection_baseChangeSnd c ε (dualNumberReductionOver R A)).symm M ≪≫
    (Scheme.Modules.pullback p).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso p⟩

theorem IsDeformationClassMap.surjective
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c}
    {A : Type u} [CommRing A] [Algebra R A] {𝒱 : C.TwoAffineOpenCover}
    {δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱} (hδ : IsDeformationClassMap c ε A 𝒱 δ) :
    Function.Surjective δ := by
  intro x
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let V := 𝒱.pullback c (DualNumber A)
  let u : Γ(pullback c (specMap R (DualNumber A)), V.U0 ⊓ V.U1) := oneAddEpsMul A 𝒱 c t
  have unit : IsUnit u := isUnit_iff_exists_inv.mpr
    ⟨oneAddEpsMul A 𝒱 c (-t), (mul_comm _ _).trans (transition_inv A 𝒱 c t)⟩
  obtain ⟨M, a, b, ha, hb, eq⟩ := Scheme.Modules.exists_isFrameOn_of_isUnit V.U0 V.U1 u unit
  let opens : Bool → (pullback c (specMap R (DualNumber A))).Opens :=
    Bool.rec (motive := fun _ => (pullback c (specMap R (DualNumber A))).Opens) V.U0 V.U1
  have cov : ⨆ i, opens i = ⊤ :=
    (iSup_bool_eq (f := opens)).trans ((sup_comm _ _).trans V.sup_eq_top)
  have line : Scheme.Modules.IsInvertible M :=
    Scheme.Modules.isInvertible_of_frameCover opens cov
      (Bool.rec (motive := fun i => Γ(M, opens i)) a b) (by
        intro i
        cases i
        · exact ha
        · exact hb)
  let red := HomOver.stage 𝒱 c (TrivSqZeroExt.fstHom R A A)
  have value : red.map01 u = 1 := by
    change red.map01 (oneAddEpsMul A 𝒱 c t) = 1
    have nil : (TrivSqZeroExt.fstHom R A A).toRingHom (DualNumber.eps : DualNumber A) = 0 :=
      DualNumber.fst_eps
    rw [transition_smul, map_add, LinearMap.map_smulₛₗ, nil, zero_smul, add_zero]
    exact map_one (red.hom.appLE _ _ red.inf_le).hom
  obtain ⟨l, r, hl, hr, h⟩ := red.exists_isFrameOn_pullback_of_map_eq_smul M a b ha hb u eq
  rw [value] at h
  have trivial := trivial_transition (𝒱.pullback c A) hl hr h
  let bundle : RigidifiedLineBundle c ε (specMap R (DualNumber A)) :=
    ⟨M, line, pin_reduction c ε A M line trivial⟩
  let rep : RigKerDualNumber.Carrier c ε A := ⟨bundle, trivial⟩
  exact ⟨Quotient.mk _ rep, hδ rep a b t ha hb eq⟩

end AlgebraicGeometry.RelPicard
