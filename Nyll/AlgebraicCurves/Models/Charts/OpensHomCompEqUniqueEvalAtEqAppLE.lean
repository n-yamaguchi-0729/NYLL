/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Models.Construction.Basic
import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
import Nyll.AlgebraicCurves.Models.FunctionFields.FunctionFieldGermRestrictionResidue
import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.IsAffineOpenEqAppLEEqAppLEEq
import Nyll.SchemeTheory.Morphisms.AppLECongr

/-! # Reconstructing a chart map by interpolation on a curve

Read the prescribed rational functions as sections of the open obtained
by deleting the exceptional places. Uniqueness on this open makes the
interpolation operator a homomorphism over the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u vF

namespace AlgebraicCurve.CurveModel

private theorem interpolationHom {A B R ι : Type*} [CommRing A] [CommRing B] [CommRing R]
    (left : ι → A →+* R) (right : ι → B →+* R)
    (unique : ∀ a, ∃! b, ∀ i, right i b = left i a) :
    ∃ f : A →+* B, (∀ a i, right i (f a) = left i a) ∧
      ∀ a b, (∀ i, right i b = left i a) → f a = b := by
  choose f test uniq using unique
  have eq (a b) (h : ∀ i, right i b = left i a) : f a = b := (uniq a b h).symm
  exact ⟨{
    toFun := f
    map_one' := eq _ _ fun i => by rw [map_one, map_one]
    map_zero' := eq _ _ fun i => by rw [map_zero, map_zero]
    map_add' := fun a b => eq _ _ fun i => by rw [map_add, test, test, map_add]
    map_mul' := fun a b => eq _ _ fun i => by rw [map_mul, test, test, map_mul]
  }, test, eq⟩

private theorem sectionOnTop {K : Type u} [Field K] {X : Scheme.{u}}
    (b : X ⟶ Spec (.of K)) (p : Spec (.of K) ⟶ X) (hOver : p ≫ b = 𝟙 _)
    (V : X.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) :
    b.appLE ⊤ V le_top ≫ p.appLE V ⊤ h = 𝟙 _ := by
  erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_top_eq_appTop, hOver,
    Scheme.Hom.id_appTop]

theorem exists_opens_hom_comp_eq_of_existsUnique_evalAt_eq_appLE
    (F : Type vF) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (M : CurveModel ℂ F)
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (w : Place ℂ F → {P : Spec (CommRingCat.of ℂ) ⟶ Y // P ≫ pY = 𝟙 _})
    (U : Y.Opens) (hU : IsAffineOpen U)
    (hA : Set.Finite {v : Place ℂ F | ¬ (⊤ ≤ (w v).val ⁻¹ᵁ U)})
    (hB : ∀ φ : Γ(Y, U), ∃! ξ : F, ∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).val ⁻¹ᵁ U),
      ξ ∈ v.toValuationSubring ∧
        Place.evalAt v ξ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).val.appLE U ⊤ h) φ)) :
    ∃ (V : M.C.Opens),
      (∀ x : M.C, x ∈ V ↔ ∀ hx : x ∈ closedPoints M.C, ⊤ ≤ (w (M.placeEquiv ⟨x, hx⟩)).val ⁻¹ᵁ U) ∧
      ∃ W : (V : Scheme.{0}) ⟶ Y,
        W ≫ pY = V.ι ≫ M.toBase ∧
        ∀ (p : {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _})
          (q : Spec (CommRingCat.of ℂ) ⟶ (V : Scheme.{0})), q ≫ V.ι = p.val →
          q ≫ W = (w (M.pointEquivPlace p)).val := by
  classical
  let S : Set (Place ℂ F) := {v | ¬ (⊤ ≤ (w v).val ⁻¹ᵁ U)}
  let centre (v : Place ℂ F) := (M.placeEquiv.symm v).val
  have closed : IsClosed (centre '' S) := by
    rw [← Set.biUnion_of_singleton (centre '' S)]
    apply (hA.image centre).isClosed_biUnion
    rintro _ ⟨v, _, rfl⟩
    exact (M.placeEquiv.symm v).property
  let V : M.C.Opens := ⟨(centre '' S)ᶜ, closed.isOpen_compl⟩
  have test (x : M.C) : x ∈ V ↔
      ∀ hx : x ∈ closedPoints M.C, ⊤ ≤ (w (M.placeEquiv ⟨x, hx⟩)).val ⁻¹ᵁ U := by
    constructor
    · intro h hx
      by_contra miss
      exact h ⟨M.placeEquiv ⟨x, hx⟩, miss, congrArg Subtype.val (M.placeEquiv.symm_apply_apply _)⟩
    · rintro h ⟨v, miss, rfl⟩
      have applies := h (M.placeEquiv.symm v).property
      change ⊤ ≤ (w (M.placeEquiv (M.placeEquiv.symm v))).val ⁻¹ᵁ U at applies
      rw [Equiv.apply_symm_apply] at applies
      exact miss applies
  have atPlace (v) : centre v ∈ V ↔ ⊤ ≤ (w v).val ⁻¹ᵁ U := by
    rw [test]
    constructor
    · intro h
      have applies := h (M.placeEquiv.symm v).property
      change ⊤ ≤ (w (M.placeEquiv (M.placeEquiv.symm v))).val ⁻¹ᵁ U at applies
      rwa [Equiv.apply_symm_apply] at applies
    · intro h _
      change ⊤ ≤ (w (M.placeEquiv (M.placeEquiv.symm v))).val ⁻¹ᵁ U
      rwa [Equiv.apply_symm_apply]
  have : Nonempty V := by
    refine ⟨⟨genericPoint M.C, (test _).mpr fun h => ?_⟩⟩
    exact (M.closed_ne_generic ⟨_, h⟩ rfl).elim
  let I := {v : Place ℂ F // ⊤ ≤ (w v).val ⁻¹ᵁ U}
  let p (v : I) := M.pointEquivPlace.symm v.val
  have inside (v : I) : ⊤ ≤ (p v).val ⁻¹ᵁ V := by
    intro z _
    have ez : z = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    have c : (p v).val z = centre v.val := by
      rw [ez, ← pointEquivClosedPoint_apply_coe M.toBase (p v)]
      have eq : M.placeEquiv (pointEquivClosedPoint M.toBase (p v)) = v.val :=
        M.pointEquivPlace.apply_symm_apply v.val
      exact congrArg Subtype.val (M.placeEquiv.eq_symm_apply.mpr eq)
    rw [Scheme.Hom.mem_preimage, c]
    exact (atPlace v.val).mpr v.property
  let l (v : I) := (w v.val).val.appLE U ⊤ v.property
  let r (v : I) := (p v).val.appLE V ⊤ (inside v)
  let read := M.ffEquiv.symm.toRingHom.comp (algebraMap Γ(M.C, V) M.C.functionField)
  have faithful : Function.Injective read :=
    M.ffEquiv.symm.injective.comp (M.C.germToFunctionField_injective V)
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  have value (b : Γ(M.C, V)) (v : I) :
      read b ∈ v.val.toValuationSubring ∧ v.val.evalAt (read b) = e.hom (r v b) := by
    obtain ⟨mem, zero⟩ :=
      M.ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
        V b (p v) (inside v)
    have eq : M.pointEquivPlace (p v) = v.val := M.pointEquivPlace.apply_symm_apply v.val
    rw [eq] at mem zero
    exact ⟨mem, v.val.evalAt_eq_of_sub_mem_nonunits zero⟩
  have unique (a : Γ(Y, U)) : ∃! b : Γ(M.C, V), ∀ v : I, r v b = l v a := by
    obtain ⟨z, hz, only⟩ := hB a
    have reg : z ∈ read.range := (M.mem_sectionRange_iff V z).mpr
      (fun v h => (hz v ((atPlace v).mp h)).1)
    obtain ⟨b, hb⟩ := reg
    refine ⟨b, fun v => ?_, ?_⟩
    · apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      exact (value b v).2.symm.trans
        (by rw [show read b = z from hb]; exact (hz v.val v.property).2)
    · intro c hc
      apply faithful
      refine (only (read c) fun v h => ?_).trans hb.symm
      exact ⟨(value c ⟨v, h⟩).1, (value c ⟨v, h⟩).2.trans (congrArg e.hom (hc ⟨v, h⟩))⟩
  obtain ⟨φ, point, identify⟩ := interpolationHom (fun v => (l v).hom) (fun v => (r v).hom) unique
  let θ : Γ(Y, U) ⟶ Γ(M.C, V) := CommRingCat.ofHom φ
  have base : pY.appLE ⊤ U le_top ≫ θ = M.toBase.appLE ⊤ V le_top := by
    ext a
    apply identify
    intro v
    exact (ConcreteCategory.congr_hom
      ((sectionOnTop M.toBase (p v).val (p v).property V (inside v)).trans
        (sectionOnTop pY (w v.val).val (w v.val).property U v.property).symm) a)
  let j := V.ι.appLE V ⊤ V.ι_preimage_self.ge
  let W := V.toScheme.toSpecΓ ≫ Spec.map (θ ≫ j) ≫ hU.fromSpec
  refine ⟨V, test, W, ?_, ?_⟩
  · have proj : hU.fromSpec ≫ pY = Spec.map (e.inv ≫ pY.appLE ⊤ U le_top) := by
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
      exact (IsAffineOpen.SpecMap_appLE_fromSpec pY (isAffineOpen_top _) hU le_top).symm
    have sq : (e.inv ≫ pY.appLE ⊤ U le_top) ≫ θ ≫ j = (V.ι ≫ M.toBase).affineCoefficients := by
      refine (Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·) ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) base).trans ?_)
      exact (Scheme.Hom.appLE_comp_appLE V.ι M.toBase ⊤ V ⊤ le_top V.ι_preimage_self.ge).trans
        (V.ι ≫ M.toBase).appLE_top_eq_appTop
    unfold W
    rw [Category.assoc, Category.assoc, proj, ← Spec.map_comp, sq,
      Scheme.Hom.toSpecΓ_affineCoefficients]
  · intro a q hq
    have ha : (M.pointEquivPlace a) ∈ {v | ⊤ ≤ (w v).val ⁻¹ᵁ U} := by
      apply (atPlace _).mp
      rw [show centre (M.pointEquivPlace a) = a.val (IsLocalRing.closedPoint ℂ) by
        unfold centre
        rw [pointEquivPlace_apply, ← placeEquiv_apply, Equiv.symm_apply_apply,
          pointEquivClosedPoint_apply_coe], ← hq]
      exact (q (IsLocalRing.closedPoint ℂ)).property
    let v : I := ⟨M.pointEquivPlace a, ha⟩
    have lift : q ≫ V.ι = (p v).val :=
      hq.trans (congrArg Subtype.val (M.pointEquivPlace.symm_apply_apply a)).symm
    have ev : j ≫ q.appTop = r v := by
      rw [← q.appLE_top_eq_appTop]
      exact (Scheme.Hom.appLE_comp_appLE q V.ι V ⊤ ⊤ V.ι_preimage_self.ge le_top).trans
        (Scheme.Hom.appLE_congr_hom lift V ⊤ _ (inside v))
    have readback : (θ ≫ j) ≫ q.appTop = l v := by
      rw [Category.assoc, ev]
      exact CommRingCat.hom_ext (RingHom.ext fun b => point b v)
    have eval : (q ≫ V.toScheme.toSpecΓ) ≫ Spec.map (θ ≫ j) = Spec.map (l v ≫ e.hom) := by
      rw [Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, Category.assoc,
        ← Spec.map_comp, readback, Spec.map_comp]
    unfold W
    rw [← Category.assoc, ← Category.assoc, eval]
    exact hU.fromSpec_coordinates (w v.val).val v.property

end AlgebraicCurve.CurveModel
