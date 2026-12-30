/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import Nyll.SchemeTheory.Affine.SeparatedIntersections
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingZeroAddMulNegRestrictIsFibreReading
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingEq

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.SmallExtensionIsPicDeformationCocycle

/-! # Independence of Picard deformation readings

Normalize the frames on both sides. Their pointwise ratio then differs
from one by a section of the square-zero kernel. Reading those differences
provides a primitive for the change of cochain.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
universe u

namespace AlgebraicGeometry.SmallExtension
open Scheme.TwoAffineOpenCover Scheme.Modules

theorem IsPicDeformationCocycle.adapted
    {B k : Type u} [CommRing B] [Field k]
    {V : Type u} [AddCommGroup V] [Module k V] [Module B V] {ι : V →ₗ[B] B}
    {X Y Z : Scheme.{u}} {f : X ⟶ Spec (.of B)} {fk : Z ⟶ Spec (.of k)}
    {i : Z ⟶ X} {g : Y ⟶ X} [IsAffineHom g] [IsAffineHom i]
    {K : X.OrderedAffineCover} {M : X.Modules}
    {φ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit Y.ringCatSheaf}
    {w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (K.preimage i) 1}
    (hw : IsPicDeformationCocycle V ι f fk i g K M φ w) :
    ∃ σ : CechTrivialisation K M,
      (σ.comap g = fun a => (Scheme.Modules.pullback ((K.preimage g).U a).ι).mapIso φ ≪≫
        pullbackUnitIso ((K.preimage g).U a).ι) ∧
      ∀ s : K.Idx 1, IsFibreReading V ι f fk i (K.inter s) ((K.preimage i).inter s)
        (K.preimage_inter i s).le (σ.transition s - 1)
        ((LinearMap.proj (R := k) (φ := fun t : (K.preimage i).Idx 1 =>
          (OModulePresheaf.unit fk).obj ((K.preimage i).inter t)) s).comp w) := by
  obtain ⟨τ, x, y, inv, base, read⟩ := hw
  obtain ⟨σ, scale, edge⟩ := τ.exists_forall_transition_eq_mul_mul x y inv
  refine ⟨σ, ?_, fun s => by rw [edge]; exact read s⟩
  funext a
  have h := CechTrivialisation.ratio_comap g τ σ a
  erw [scale a, base] at h
  have eq := unitAutSection_injective _ h
  have compare := congrArg (Iso.trans ((τ.comap g) a)) eq
  erw [Iso.self_symm_id_assoc, Iso.self_symm_id_assoc] at compare
  exact compare

private theorem difference {A : Type*} [CommRing A] (x y t : A)
    (hx : x * x = 0) (hxy : x * y = 0) (htx : (t - 1) * x = 0)
    (hty : (t - 1) * y = 0) (u : A) (hu : u * (1 + x) = 1) :
    t * u * (1 + y) - 1 = t - 1 + y + -x := by
  have inv : u = 1 - x := left_inv_eq_right_inv hu (by linear_combination -hx)
  rw [inv]
  linear_combination hty - htx - t * hxy

theorem sub_mem_range_d_of_isPicDeformationCocycle_of_isPicDeformationCocycle
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g : X₀ ⟶ X) [IsAffineHom g]
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom
      i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w w' : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain
      (𝒰.preimage i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) (hw' : IsPicDeformationCocycle V ι f fk i
      g 𝒰 M φ₀ w') :
    ∀ ξ : Module.Dual (ResidueField B₁) V,
      w ξ - w' ξ ∈ LinearMap.range ((OModulePresheaf.unit fk).d (𝒰.preimage i) 0) := by
  classical
  obtain ⟨τ, base, read⟩ := hw.adapted
  obtain ⟨σ, base', read'⟩ := hw'.adapted
  have nil : RingHom.ker π ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, ← hsmall]
    exact Ideal.mul_mono_right hI
  have sections := f.ker_app_of_closed_baseChange f₀ g (CommRingCat.ofHom π) hg hπ
  have diag : IsAffineHom (Limits.pullback.diagonal (terminal.from X)) := by
    rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  let c (a : 𝒰.ι) := unitAutSection (𝒰.U a) ((τ a).symm ≪≫ σ a) - 1
  have kernel (a) : c a ∈ RingHom.ker (g.app (𝒰.U a)).hom := by
    unfold c
    rw [RingHom.mem_ker, map_sub, map_one, ← CechTrivialisation.ratio_comap,
      base, base']
    erw [Iso.symm_self_id, unitAutSection_refl, sub_self]
  have chart (a : 𝒰.ι) := isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
    V ι f fk i (𝒰.U a) ((𝒰.preimage i).U a) le_rfl
  choose γ valid using fun a => (chart a).2.2.2.2.2 (c a) (by
    let := algebraOfHom f (𝒰.U a)
    have h := kernel a
    rw [sections _ (𝒰.isAffineOpen a)] at h
    rw [hιI]
    exact h)
  intro ξ
  let K := 𝒰.preimage i
  let F := OModulePresheaf.unit fk
  let primitive : F.cochain K 0 := fun t => F.res (K.inter_le t 0) (γ (t.val 0) ξ)
  refine ⟨-primitive, ?_⟩
  rw [map_neg, neg_eq_iff_eq_neg, neg_sub]
  funext s
  have aff : IsAffineOpen (𝒰.inter s) := IsAffineOpen.iInf fun j => 𝒰.isAffineOpen _
  let r (j : Fin 2) := (X.presheaf.map (homOfLE (𝒰.inter_le s j)).op).hom
  let b (j : Fin 2) := r j (c (s.val j))
  have van (j : Fin 2) : b j ∈ RingHom.ker (g.app (𝒰.inter s)).hom := by
    have nat := congrArg (fun m => m.hom (c (s.val j))) (g.naturality (homOfLE (𝒰.inter_le s j)).op)
    rw [RingHom.mem_ker]
    refine nat.trans ?_
    rw [CommRingCat.comp_apply, RingHom.mem_ker.mp (kernel _), map_zero]
  have kill {x y} (hx : x ∈ RingHom.ker (g.app (𝒰.inter s)).hom)
      (hy : y ∈ RingHom.ker (g.app (𝒰.inter s)).hom) : x * y = 0 := by
    have prod := Ideal.mul_mem_mul hx hy
    rw [← pow_two, sections _ aff, CommRingCat.hom_ofHom, ← Ideal.map_pow, nil,
      Ideal.map_bot, Ideal.mem_bot] at prod
    exact prod
  have red : τ.transition s - 1 ∈ RingHom.ker (g.app (𝒰.inter s)).hom := by
    rw [RingHom.mem_ker, map_sub,
      CechTrivialisation.transition_reduces_to_one g τ φ₀ base s,
      map_one, sub_self]
  have scalar (j : Fin 2) : 1 + b j =
      r j (unitAutSection _ ((τ (s.val j)).symm ≪≫ σ (s.val j))) := by
    unfold b c
    rw [map_sub, map_one]
    abel
  have edge : σ.transition s - 1 = τ.transition s - 1 + b 1 + -b 0 := by
    rw [CechTrivialisation.transition_change_frame τ σ s, ← scalar 1]
    apply difference _ _ _ (kill (van 0) (van 0)) (kill (van 0) (van 1))
      (kill red (van 0)) (kill red (van 1))
    rw [scalar]
    unfold r
    erw [← map_mul, ← unitAutSection_trans,
      TrivialisationTransport.symm_trans_trans_symm_trans, Iso.symm_self_id,
      unitAutSection_refl, map_one]
  have restricted (j : Fin 2) := (chart (s.val j)).2.2.2.2.1 _ _ _ _
    (𝒰.inter_le s j) (K.inter_le s j) (𝒰.preimage_inter i s).le (valid (s.val j))
  obtain ⟨_, plus, _, neg, _, _⟩ :=
    isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
      V ι f fk i _ _ ((𝒰.preimage_inter i s).le)
  have h := read' s
  rw [edge] at h
  have eq := IsFibreReading.eq_of_isFibreReading_of_flat V ι hι f fk i hi _ aff _
    (𝒰.preimage_inter i s).le _ _ _ h
    (plus _ _ _ _ (plus _ _ _ _ (read s) (restricted 1)) (neg _ _ (restricted 0)))
  have val : w' ξ s = w ξ s + F.res (K.inter_le s 1) (γ (s.val 1) ξ) +
      -F.res (K.inter_le s 0) (γ (s.val 0) ξ) := LinearMap.congr_fun eq ξ
  change F.d K 0 primitive s = w' ξ s - w ξ s
  rw [val, OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [primitive, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul]
  erw [F.res_res, F.res_res]
  change F.res (K.inter_le s 1) (γ (s.val 1) ξ) + -F.res (K.inter_le s 0) (γ (s.val 0) ξ) = _
  abel

end AlgebraicGeometry.SmallExtension
