/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.IsFrameOnNormAppEqNormSmul
import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.NormUnitIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit
import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.AlgebraStandardSmoothDVRLocalizationAtPrime
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.IdealSpanAlgebraNormEq

/-! # Norm of the divisor of a rational point

On an affine chart the point either gives the zero quotient ring or has
residue field the base field. In the latter case the DVR norm calculation
identifies the equation of the image divisor, including its multiplicity.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open NormTransition (E)

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

private theorem fieldOpen {U : (Spec (.of K)).Opens} {z : Spec (.of K)} (hz : z ∈ U) :
    U = ⊤ := by
  have : Subsingleton ↥(Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact top_unique fun w _ => (Subsingleton.elim z w) ▸ hz

private theorem smoothChart (t : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 t]
    (V : X.Opens) (y : X) (hy : y ∈ V) :
    ∃ U : X.affineOpens, y ∈ U.val ∧ U.val ≤ V ∧
      RingHom.IsStandardSmoothOfRelativeDimension 1 (t.appLE ⊤ U.val le_top).hom := by
  obtain ⟨S, _, W, aff, mem, sub, smooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := t) y
  have eq : S = ⊤ := fieldOpen (z := t y) (sub mem)
  subst S
  obtain ⟨a, h, ha⟩ := aff.exists_basicOpen_le (V := V) ⟨y, hy⟩ mem
  refine ⟨⟨_, aff.basicOpen a⟩, ha, h, ?_⟩
  let r := X.presheaf.map (homOfLE (X.basicOpen_le a)).op
  let _ := r.hom.toAlgebra
  have : IsLocalization.Away a Γ(X, X.basicOpen a) := aff.isLocalization_basicOpen a
  have loc : RingHom.IsStandardSmoothOfRelativeDimension 0 r.hom :=
    RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway a
  have result := loc.comp smooth
  dsimp only [r] at result
  rwa [← CommRingCat.hom_comp, Scheme.Hom.appLE_map] at result

/-- Both kernels are computed against the same ring of sections on the point. -/
private theorem normEquation (t : X ⟶ Spec (.of K)) (U : X.affineOpens)
    (smooth : RingHom.IsStandardSmoothOfRelativeDimension 1 (t.appLE ⊤ U.val le_top).hom)
    (π : Y ⟶ X) (p : Spec (.of K) ⟶ Y) [IsClosedImmersion (p ≫ π)]
    (a : Γ(Y, π ⁻¹ᵁ U.val)) (eq : RingHom.ker (p.app (π ⁻¹ᵁ U.val)).hom = Ideal.span {a}) :
    let : Algebra Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val) := (π.app U.val).hom.toAlgebra
    ∀ [Module.Free Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val)] [Module.Finite Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val)],
      Ideal.span {Algebra.norm Γ(X, U.val) a} = RingHom.ker ((p ≫ π).app U.val).hom := by
  intro alg free fin
  let W := p ⁻¹ᵁ (π ⁻¹ᵁ U.val)
  by_cases empty : W = ⊥
  · have hsub : Subsingleton Γ(Spec (.of K), W) := by
      rw [empty]
      exact CommRingCat.subsingleton_of_isTerminal (Spec (.of K)).sheaf.isTerminalOfEmpty
    have unit : IsUnit a := by
      rw [← Ideal.span_singleton_eq_top, ← eq, Ideal.eq_top_iff_one, RingHom.mem_ker]
      exact Subsingleton.elim _ _
    rw [Ideal.span_singleton_eq_top.mpr (unit.map _), eq_comm, Ideal.eq_top_iff_one,
      RingHom.mem_ker]
    exact @Subsingleton.elim _ hsub _ _
  have full : W = ⊤ := by
    by_contra ne
    exact empty (bot_unique fun z hz => (ne (fieldOpen hz)).elim)
  let η : Γ(Spec (.of K), W) ≃+* K :=
    ((Spec (.of K)).presheaf.mapIso (eqToIso full.symm).op ≪≫
      Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let χ := η.toRingHom.comp (p.app (π ⁻¹ᵁ U.val)).hom
  let m := RingHom.ker (χ.comp (algebraMap Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val)))
  have onto : Function.Surjective (χ.comp (algebraMap Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val))) :=
    η.surjective.comp ((p ≫ π).app_surjective U.val U.property)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ onto
  let k := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let _ : Algebra K Γ(X, U.val) := ((t.appLE ⊤ U.val le_top).hom.comp k.toRingHom).toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 K Γ(X, U.val) :=
    (smooth.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv k)).toAlgebra
  obtain ⟨dom, dvr⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.isDiscreteValuationRing_localization_atPrime
      (k := K) m
  have ker {B : Type u} [CommRing B] (r : B →+* Γ(Spec (.of K), W)) :
      RingHom.ker (η.toRingHom.comp r) = RingHom.ker r := by
    ext b
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
    exact map_eq_zero_iff η.toRingHom η.injective
  exact (Ideal.span_algebraNorm_eq_of_ker_eq_span_of_isDiscreteValuationRing χ onto a
    ((ker _).trans eq) m rfl (Localization.AtPrime m)).trans (ker ((p ≫ π).app U.val).hom)

private theorem equationInFrame {M : X.Modules} (line : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (U : X.affineOpens) {v : Γ(M, U.val)} (frame : IsFrameOn v U.val)
    {a : Γ(X, U.val)} (eq : s.app U.val (unitSection U.val) = a • v) :
    (zeroSchemeIdeal s).ideal U = Ideal.span {a} := by
  have r : X.presheaf.map (homOfLE (le_refl U.val)).op = 𝟙 _ := X.presheaf.map_id _
  rw [line.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul v frame s a eq U le_rfl, r]
  rfl

private theorem normPoint (t : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 t]
    (π : Y ⟶ X) [IsFinite π] (p : Spec (.of K) ⟶ Y) [IsClosedImmersion (p ≫ π)]
    (d : ℕ) [IsIso (normModuleUnitEval π d)] (rank : IsLocallyFreeOfRank d (E π))
    {M : Y.Modules} (line : IsInvertible M) (nline : IsInvertible (normModule π d M))
    (s : 𝟙_ Y.Modules ⟶ M) (zero : zeroSchemeIdeal s = p.ker) :
    zeroSchemeIdeal (inv (normModuleUnitEval π d) ≫ (normModuleFunctor π d).map s) =
      (p ≫ π).ker := by
  let σ := inv (normModuleUnitEval π d) ≫ (normModuleFunctor π d).map s
  suffices ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      (zeroSchemeIdeal σ).ideal U = (p ≫ π).ker.ideal U by
    choose U mem eq using this
    exact Scheme.IdealSheafData.ext_of_iSup_eq_top U
      (top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩) eq
  intro x
  obtain ⟨V, hv, ⟨e⟩⟩ := line.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite π x
  obtain ⟨v, frame⟩ := exists_isFrameOn_of_pullback_iso_unit (π ⁻¹ᵁ V) e
  obtain ⟨B, hb, b, basis⟩ := rank.exists_basis x
  obtain ⟨U, mem, sub, smooth⟩ := smoothChart t (V ⊓ B) x ⟨hv, hb⟩
  refine ⟨U, mem, ?_⟩
  let W : Y.affineOpens := ⟨_, U.property.preimage π⟩
  have j : W.val ≤ π ⁻¹ᵁ V := π.preimage_mono (sub.trans inf_le_left)
  have hj := (frame.map (homOfLE j)).mono j
  obtain ⟨a, ha⟩ := (frame.bijective j j).surjective (s.app W.val (unitSection W.val))
  have eq := equationInFrame line s W hj ha.symm
  rw [zero, Scheme.Hom.ker_apply] at eq
  let r := homOfLE (sub.trans inf_le_right)
  let f := fun i => (E π).presheaf.map r.op (b i)
  have hf (A : X.Opens) (h : A ≤ U.val) :
      ∃ c : Module.Basis (Fin d) Γ(X, A) Γ(E π, A),
        ∀ i, c i = (E π).presheaf.map (homOfLE h).op (f i) := by
    obtain ⟨c, hc⟩ := basis A (h.trans r.le)
    refine ⟨c, fun i => (hc i).trans ?_⟩
    exact PresheafOfModules.map_comp_apply (E π).val r.op (homOfLE h).op _
  let _ : Algebra Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val) := (π.app U.val).hom.toAlgebra
  obtain ⟨c, _⟩ := hf U.val le_rfl
  let base : Module.Basis (Fin d) Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val) := c
  have : Module.Free Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val) := Module.Free.of_basis base
  have : Module.Finite Γ(X, U.val) Γ(Y, π ⁻¹ᵁ U.val) := Module.Finite.of_basis base
  obtain ⟨w, hw, scalar⟩ :=
    exists_isFrameOn_normModule_and_app_eq_norm_smul π d s U.val f hf _ hj a ha.symm
  rw [Scheme.Hom.ker_apply]
  exact (equationInFrame nline σ U hw scalar).trans (normEquation t U smooth π p a eq)

theorem nonempty_normModule_invModule_ker_iso
    {K : Type u} [Field K] {X X' : Scheme.{u}}
    (t : X ⟶ Spec (CommRingCat.of K)) (t' : X' ⟶ Spec (CommRingCat.of K))
    [IsSeparated t] [IsSeparated t'] [SmoothOfRelativeDimension 1 t] [SmoothOfRelativeDimension 1
      t']
    (π : X' ⟶ X) (hπ : π ≫ t = t') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : X, π.finrank y = d)
    (x' : {q : Spec (CommRingCat.of K) ⟶ X' // q ≫ t' = 𝟙 _}) :
    Nonempty (Scheme.Modules.normModule π d (x'.val.ker).invModule ≅
      ((x'.val ≫ π).ker).invModule) := by
  let p := x'.val
  have over : (p ≫ π) ≫ t = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hπ).trans x'.property)
  have : IsClosedImmersion ((p ≫ π) ≫ t) := by
    rw [over]
    infer_instance
  have : IsClosedImmersion (p ≫ π) := IsClosedImmersion.of_comp _ t
  have : IsIso (normModuleUnitEval π d) := isIso_normModuleUnitEval π d hd
  have source := p.isInvertible_ker_of_comp_eq_id (p := t') x'.property
  have target := (p ≫ π).isInvertible_ker_of_comp_eq_id (p := t) over
  have line := source.isInvertible_invModule
  have nline := line.normModule π d hd
  have eq := normPoint t π p d ((IsInvertible.unit X').rank_pushforward π d hd)
    line nline _ source.zeroSchemeIdeal_invModuleSection
  change Nonempty (normModule π d p.ker.invModule ≅ (p ≫ π).ker.invModule)
  rw [← eq] at target ⊢
  exact ⟨(nline.exists_iso_invModule_zeroSchemeIdeal _ target).choose⟩

end AlgebraicGeometry.Scheme.Modules
