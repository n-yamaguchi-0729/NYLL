/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBasicOpenRefinementBasisPushforward
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.JacobianVarieties.Picard.Deformation.BasisPushforwardDualNumberThickening
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnNormMapEqOneAddEpsMulTraceSmul
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.TraceEqZeroFinrankEqChar
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange
public import Nyll.JacobianVarieties.Picard.BaseChange.IsPullbackBaseChangeSndCurveChange

/-! # Norms of line bundles after extension to the dual numbers -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory

namespace DualNorm

noncomputable section

/-- Prune empty members of a two-chart cover while retaining a local property. -/
private theorem prune {X : Scheme.{u}} [Nonempty X] (V : X.TwoAffineOpenCover)
    (P : X.Opens → Prop) (h : P V.U0) (k : P V.U1) :
    ∃ W : X.TwoAffineOpenCover, (W.U0 : Set X).Nonempty ∧ (W.U1 : Set X).Nonempty ∧
      P W.U0 ∧ P W.U1 := by
  have full (H : IsAffineOpen (⊤ : X.Opens)) (p : P ⊤) :
      ∃ W : X.TwoAffineOpenCover, (W.U0 : Set X).Nonempty ∧ (W.U1 : Set X).Nonempty ∧
        P W.U0 ∧ P W.U1 :=
    ⟨⟨⊤, ⊤, H, H, by rw [sup_idem], by rw [inf_idem]; exact H⟩,
      Set.univ_nonempty, Set.univ_nonempty, p, p⟩
  have empty (U : X.Opens) (e : ¬ (U : Set X).Nonempty) : U = ⊥ :=
    TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp e)
  by_cases m : (V.U0 : Set X).Nonempty
  · by_cases n : (V.U1 : Set X).Nonempty
    · exact ⟨V, m, n, h, k⟩
    · have eq : V.U0 = ⊤ := by simpa only [empty _ n, sup_bot_eq] using V.sup_eq_top
      exact full (eq ▸ V.isAffineOpen_U0) (eq ▸ h)
  · have eq : V.U1 = ⊤ := by simpa only [empty _ m, bot_sup_eq] using V.sup_eq_top
    exact full (eq ▸ V.isAffineOpen_U1) (eq ▸ k)

/-- Local freeness of rank d on the indicated chart. -/
abbrev chartBasis {X Y : Scheme.{u}} (p : X ⟶ Y) (d : ℕ) (U : Y.Opens) : Prop :=
  let M := (Scheme.Modules.pushforward p).obj (𝟙_ X.Modules)
  ∃ e : Fin d → Γ(M, U), ∀ (W : Y.Opens) (hW : W ≤ U),
    ∃ b : Module.Basis (Fin d) Γ(Y, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (y : Y ⟶ Spec (.of K)) (f : Y ⟶ X) (hf : f ≫ c = y)

scoped instance isIso_specMap_self : IsIso (specMap K K) := by
  simp only [specMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

scoped instance isIso_fst_specMap_self : IsIso (pullback.fst c (specMap K K)) :=
  (IsPullback.of_hasPullback c (specMap K K)).isIso_fst_of_isIso

theorem isIntegral_pullback_specMap_self [IsIntegral X] : IsIntegral (pullback c (specMap K K)) :=
  IsIntegral.of_isIso (asIso (pullback.fst c (specMap K K))).inv

section
variable {T : Scheme.{u}} (t : T ⟶ Spec (.of K))

scoped instance isFinite_curveChange [IsFinite f] : IsFinite (curveChange f hf t) :=
  NormChange.isFinite_mapT c y t f hf

scoped instance flat_curveChange [Flat f] : Flat (curveChange f hf t) :=
  NormChange.flat_mapT c y t f hf

scoped instance locallyOfFinitePresentation_curveChange [LocallyOfFinitePresentation f] :
    LocallyOfFinitePresentation (curveChange f hf t) :=
  NormChange.locallyOfFinitePresentation_mapT c y t f hf

scoped instance isAffineHom_curveChange [IsAffineHom f] : IsAffineHom (curveChange f hf t) :=
  NormChange.stable c y t f hf @IsAffineHom inferInstance

end

theorem adapted [IsIntegral X] (small : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    (V : X.TwoAffineOpenCover) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {d : ℕ} (rank : ∀ x, f.finrank x = d) :
    ∃ W : X.TwoAffineOpenCover,
      ((W.pullback c K).U0 : Set (pullback c (specMap K K) : Scheme.{u})).Nonempty ∧
      ((W.pullback c K).U1 : Set (pullback c (specMap K K) : Scheme.{u})).Nonempty ∧
      chartBasis (curveChange f hf (specMap K K)) d (W.pullback c K).U0 ∧
      chartBasis (curveChange f hf (specMap K K)) d (W.pullback c K).U1 := by
  have : IsIntegral (pullback c (specMap K K)) := isIntegral_pullback_specMap_self c
  let i := asIso (pullback.fst c (specMap K K))
  let e := Scheme.homeoOfIso i
  have small' (Z : Set ↥(pullback c (specMap K K))) (cl : IsClosed Z) (pr : Z ≠ Set.univ) :
      Z.Finite := by
    apply Set.Finite.of_finite_image _ e.injective.injOn
    exact small _ (e.isClosedMap _ cl) fun he =>
      pr (e.injective.image_injective (he.trans (Set.image_univ_of_surjective e.surjective).symm))
  obtain ⟨B, l, r, -, -⟩ := prune (V.pullback c K) (fun _ => True) trivial trivial
  obtain ⟨_, _, A, -, -, a, b⟩ := exists_basicOpen_refinement_basis_pushforward
    (curveChange f hf (specMap K K)) d (NormChange.finrank_mapT c y _ f hf rank) small' B l r
  obtain ⟨W, p, q, m, n⟩ := prune A (chartBasis (curveChange f hf (specMap K K)) d) a b
  refine ⟨W.inverseImage i.inv, ?_⟩
  have rev (U : (pullback c (specMap K K)).Opens) : i.hom ⁻¹ᵁ i.inv ⁻¹ᵁ U = U := by
    rw [← Scheme.Hom.comp_preimage, i.hom_inv_id]; rfl
  have h₀ : ((W.inverseImage i.inv).pullback c K).U0 = W.U0 := rev _
  have h₁ : ((W.inverseImage i.inv).pullback c K).U1 = W.U1 := rev _
  rw [h₀, h₁]
  exact ⟨p, q, m, n⟩

/-- The two affine charts pulled back along the finite morphism. -/
abbrev preimageCover [IsAffineHom f] (V : X.TwoAffineOpenCover) := V.inverseImage f

section
variable (A : Type u) [CommRing A] [Algebra K A] [IsAffineHom f] (V : X.TwoAffineOpenCover)

theorem preimageCover_pullback_U0 :
    ((preimageCover f V).pullback y A).U0 =
      curveChange f hf (specMap K A) ⁻¹ᵁ (V.pullback c A).U0 :=
  congrArg (fun p => p ⁻¹ᵁ V.U0) (curveChange_to_curve f hf (specMap K A)).symm

theorem preimageCover_pullback_U1 :
    ((preimageCover f V).pullback y A).U1 =
      curveChange f hf (specMap K A) ⁻¹ᵁ (V.pullback c A).U1 :=
  congrArg (fun p => p ⁻¹ᵁ V.U1) (curveChange_to_curve f hf (specMap K A)).symm

/-- The map of covers induced by scalar extension. -/
def homOver :
    HomOver (RingHom.id A) (V.pullback c A) (pullback.snd c (specMap K A))
      ((preimageCover f V).pullback y A) (pullback.snd y (specMap K A)) :=
  ⟨curveChange f hf (specMap K A), by
    rw [curveChange_snd]
    change _ = _ ≫ Spec.map (𝟙 _)
    rw [Spec.map_id, Category.comp_id],
    (preimageCover_pullback_U0 c y f hf A V).le, (preimageCover_pullback_U1 c y f hf A V).le⟩

theorem homOver_hom : (homOver c y f hf A V).hom = curveChange f hf (specMap K A) := rfl

theorem isPullback_thickening :
    IsPullback (homOver c y f hf (DualNumber A) V).hom
      (dualNumberThickening A (preimageCover f V) y).hom (dualNumberThickening A V c).hom
      (homOver c y f hf A V).hom :=
  (isPullback_baseChangeSnd_curveChange f hf
    (LFP.stageHom K (IsScalarTower.toAlgHom K A (DualNumber A)))).flip


/-- Identify the overlap algebra with the sections of a finite free module. -/
theorem overlap {B E : Scheme.{u}} (p : E ⟶ B) (U : B.Opens) (W : E.Opens)
    (e : W = p ⁻¹ᵁ U) {d : ℕ}
    (b : Module.Basis (Fin d) Γ(B, U) Γ((Scheme.Modules.pushforward p).obj (𝟙_ _), U)) :
    let _ := (p.appLE U W e.le).hom.toAlgebra
    ∃ (_ : Module.Free Γ(B, U) Γ(E, W)) (_ : Module.Finite Γ(B, U) Γ(E, W)),
      (let _ := (p.app U).hom.toAlgebra
       ∀ [Module.Free Γ(B, U) Γ(E, p ⁻¹ᵁ U)] [Module.Finite Γ(B, U) Γ(E, p ⁻¹ᵁ U)],
         Algebra.trace Γ(B, U) Γ(E, p ⁻¹ᵁ U) = 0) → Algebra.trace Γ(B, U) Γ(E, W) = 0 := by
  subst W
  rw [← Scheme.Hom.app_eq_appLE]
  intro alg
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, fun h => ?_⟩
  exact @h (Module.Free.of_basis b) (Module.Finite.of_basis b)

end

section
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (V : X.TwoAffineOpenCover)

theorem trace_frames {d : ℕ}
    (left : chartBasis (curveChange f hf (specMap K K)) d (V.pullback c K).U0)
    (right : chartBasis (curveChange f hf (specMap K K)) d (V.pullback c K).U1)
    (L : (pullback y (specMap K (DualNumber K))).Modules)
    (a : Γ(L, ((preimageCover f V).pullback y (DualNumber K)).U0))
    (b : Γ(L, ((preimageCover f V).pullback y (DualNumber K)).U1))
    (ha : Scheme.Modules.IsFrameOn a ((preimageCover f V).pullback y (DualNumber K)).U0)
    (hb : Scheme.Modules.IsFrameOn b ((preimageCover f V).pullback y (DualNumber K)).U1)
    (g : (deformationCharts K (preimageCover f V) y).A01)
    (eq : transitionEquation y K (preimageCover f V) L a b g) :
    let p := homOver c y f hf K V
    let _ : Algebra (deformationCharts K V c).A01
        (deformationCharts K (preimageCover f V) y).A01 :=
      (p.hom.appLE _ _ p.inf_le).hom.toAlgebra
    let N := Scheme.Modules.normModule (curveChange f hf (specMap K (DualNumber K))) d L
    ∀ [Module.Free (deformationCharts K V c).A01 (deformationCharts K (preimageCover f V) y).A01]
      [Module.Finite (deformationCharts K V c).A01 (deformationCharts K (preimageCover f V) y).A01],
      ∃ (r : Γ(N, (V.pullback c (DualNumber K)).U0)) (s : Γ(N, (V.pullback c (DualNumber K)).U1)),
        Scheme.Modules.IsFrameOn r (V.pullback c (DualNumber K)).U0 ∧
        Scheme.Modules.IsFrameOn s (V.pullback c (DualNumber K)).U1 ∧
        transitionEquation c K V N r s (Algebra.trace (deformationCharts K V c).A01
          (deformationCharts K (preimageCover f V) y).A01 g) := by
  intro p alg N free finite
  let q := homOver c y f hf (DualNumber K) V
  have sq := isPullback_thickening c y f hf K V
  have : IsAffineHom p.hom := by rw [homOver_hom]; infer_instance
  have : IsFinite q.hom := by rw [homOver_hom]; infer_instance
  have : Flat q.hom := by rw [homOver_hom]; infer_instance
  have : LocallyOfFinitePresentation q.hom := by rw [homOver_hom]; infer_instance
  let stage := LFP.stageHom K (IsScalarTower.toAlgHom K K (DualNumber K))
  have liftBasis := exists_forall_basis_pushforward_dualNumberThickening_of_forall_basis
    c y K V (preimageCover f V) p q sq d
  obtain ⟨r, hr⟩ := liftBasis _ _
    (baseChangeSnd_preimage_U0 V c stage).symm left.choose left.choose_spec
  obtain ⟨s, hs⟩ := liftBasis _ _
    (baseChangeSnd_preimage_U1 V c stage).symm right.choose right.choose_spec
  exact exists_isFrameOn_normModule_and_map_eq_oneAddEpsMul_trace_smul
    c y K V (preimageCover f V) p q sq (preimageCover_pullback_U0 c y f hf _ V)
    (preimageCover_pullback_U1 c y f hf _ V) d r hr s hs L a b ha hb g eq

end
end
end DualNorm

open DualNorm

theorem nonempty_normModule_curveChange_dualNumber_iso_unit_of_finrank_eq_char_of_forall_isClosed_eq
    {κ : Type u} [Field κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    {C C' : Scheme.{u}} [IsIntegral C] [IsIntegral C']
    (c : C ⟶ Spec (CommRingCat.of κ)) (c' : C' ⟶ Spec (CommRingCat.of κ))
    [LocallyOfFiniteType c] (𝒱 : C.TwoAffineOpenCover)
    (hC : ∀ Z : Set C, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    (f : C' ⟶ C) (hf : f ≫ c = c')
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hrk : ∀ y, f.finrank y = p)
    (hinj : ∀ x₁ x₂ : C', IsClosed ({x₁} : Set C') → IsClosed ({x₂} : Set C') → f.base x₁ = f.base
      x₂ → x₁ = x₂)
    (L : (pullback c' (Scheme.TwoAffineOpenCover.specMap κ (DualNumber κ))).Modules)
    (hL : Scheme.Modules.IsInvertible L)
    (h0 : Nonempty ((Scheme.Modules.pullback (RelPicard.baseChangeSnd c' (dualNumberReductionOver κ
      κ))).obj L ≅
      SheafOfModules.unit.{u} (pullback c' (Scheme.TwoAffineOpenCover.specMap κ κ)).ringCatSheaf)) :
    Nonempty (Scheme.Modules.normModule (curveChange f hf (Scheme.TwoAffineOpenCover.specMap κ
      (DualNumber κ))) p L ≅
      SheafOfModules.unit.{u} (pullback c (Scheme.TwoAffineOpenCover.specMap κ (DualNumber
        κ))).ringCatSheaf) := by
  obtain ⟨V, -, -, left, right⟩ := adapted c c' f hf hC 𝒱 hrk
  let W := preimageCover f V
  let q := homOver c c' f hf κ V
  let U := (V.pullback c κ).U0 ⊓ (V.pullback c κ).U1
  let T := (W.pullback c' κ).U0 ⊓ (W.pullback c' κ).U1
  have eq : T = q.hom ⁻¹ᵁ U := by
    dsimp only [U, T, W]
    rw [Scheme.Hom.preimage_inf, preimageCover_pullback_U0 c c' f hf,
      preimageCover_pullback_U1 c c' f hf]
    rfl
  have : IsIntegral (pullback c (specMap κ κ)) := isIntegral_pullback_specMap_self c
  have : IsIntegral (pullback c' (specMap κ κ)) := isIntegral_pullback_specMap_self c'
  let i := Scheme.homeoOfIso (asIso (pullback.fst c' (specMap κ κ)))
  have inj (u v : ↥(pullback c' (specMap κ κ) : Scheme.{u})) (hu : IsClosed ({u} : Set _))
      (hv : IsClosed ({v} : Set _)) (h : q.hom.base u = q.hom.base v) : u = v := by
    apply i.injective
    apply hinj
    · simpa only [Set.image_singleton] using i.isClosedMap _ hu
    · simpa only [Set.image_singleton] using i.isClosedMap _ hv
    · have r := congrArg (pullback.fst c (specMap κ κ)).base h
      change (q.hom ≫ pullback.fst c (specMap κ κ)).base u =
        (q.hom ≫ pullback.fst c (specMap κ κ)).base v at r
      rw [homOver_hom, curveChange_to_curve] at r
      exact r
  let : Algebra (deformationCharts κ V c).A01 (deformationCharts κ W c').A01 :=
    (q.hom.appLE U T q.inf_le).hom.toAlgebra
  obtain ⟨b, -⟩ := left.choose_spec U inf_le_left
  obtain ⟨free, finite, transfer⟩ := overlap q.hom U T eq b
  have : Module.Free (deformationCharts κ V c).A01 (deformationCharts κ W c').A01 := free
  have : Module.Finite (deformationCharts κ V c).A01 (deformationCharts κ W c').A01 := finite
  have hz : Algebra.trace (deformationCharts κ V c).A01 (deformationCharts κ W c').A01 = 0 := by
    apply transfer
    intro alg freeU finiteU
    exact @trace_eq_zero_of_finrank_eq_char_of_forall_isClosed_eq κ _ _ p _ _ _ _ _ _
        (pullback.snd c (specMap κ κ)) _ (curveChange f hf (specMap κ κ)) _ _ _
        (NormChange.finrank_mapT c c' _ f hf hrk) inj U (V.pullback c κ).isAffineOpen_inf
        freeU finiteU
  obtain ⟨a, z, g, ha, hz', eqg⟩ :=
    exists_isFrameOn_and_map_eq_oneAddEpsMul_smul_of_nonempty_pullback_iso_unit c' κ W L hL h0
  obtain ⟨r, s, hr, hs, eqs⟩ := trace_frames c c' f hf V left right L a z ha hz' g eqg
  refine Scheme.Modules.IsFrameOn.nonempty_iso_tensorUnit_of_map_eq_mul
    (V.pullback c (DualNumber κ)).sup_eq_top hr hs 1 ?_ 1 1 isUnit_one isUnit_one
      (by simp only [map_one, one_mul])
  · unfold transitionEquation at eqs
    rw [hz, LinearMap.zero_apply] at eqs
    simp only [oneAddEpsMul, map_zero, mul_zero, add_zero] at eqs
    erw [one_smul] at eqs
    rw [one_smul]
    exact eqs.symm

end AlgebraicGeometry.RelPicard
