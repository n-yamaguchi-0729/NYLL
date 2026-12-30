/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Iso
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackCompHomAppCompPullbackUnitIsoHom
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsUnitTransitionTransitionFaceMulEq
public import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingEq
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingZeroAddMulNegRestrictIsFibreReading
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.ComapTransition

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsoUnit
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections

/-! # Frames adapted to a square-zero thickening

Lift the change of frame on every chart before taking the transitions.
Their reductions are identities, so subtracting one linearizes composition.
The fibre reading of the resulting additive cocycle is unique by flatness.
-/

public section

open CategoryTheory IsLocalRing
universe u

namespace AlgebraicGeometry
open Scheme.TwoAffineOpenCover

namespace Scheme.Modules.CechTrivialisation

variable {X Y : Scheme.{u}} {K : X.OrderedAffineCover} {M : X.Modules}

theorem ratio_comap (g : Y ⟶ X) [IsAffineHom g] (τ σ : CechTrivialisation K M) (a : K.ι) :
    unitAutSection ((K.preimage g).U a) (((τ.comap g) a).symm ≪≫ (σ.comap g) a) =
      (g.app (K.U a)).hom (unitAutSection (K.U a) ((τ a).symm ≪≫ σ a)) := by
  let U := K.U a
  let F := pullback (g ∣_ U)
  let p := (pullbackComp (g ⁻¹ᵁ U).ι g).app M ≪≫
    (pullbackCongr (morphismRestrict_ι g U).symm).app M ≪≫
      ((pullbackComp (g ∣_ U) U.ι).app M).symm
  let q := pullbackUnitIso (g ∣_ U)
  let E := (τ a).symm ≪≫ σ a
  have eq (frame : CechTrivialisation K M) : (frame.comap g) a = p ≪≫ F.mapIso (frame a) ≪≫ q := by
    simp only [comap, p, Iso.trans_assoc] ; rfl
  erw [eq, eq, TrivialisationTransport.ratio_map]
  refine (congrArg (g ⁻¹ᵁ U).topIso.hom.hom
    (pullbackUnitIso_conj_app_top_one_eq_appTop (g ∣_ U) E)).trans ?_
  rw [← AffineBaseChange.topIso_morphismRestrict_appTop_topIso g U, unitAutSection_eq]
  simp only [CategoryTheory.comp_apply]
  erw [CategoryTheory.Iso.hom_inv_id_apply U.topIso]
  rfl

theorem global_transition (φ : M ≅ SheafOfModules.unit X.ringCatSheaf)
    (s : K.Idx 1) :
    (show CechTrivialisation K M from fun a =>
      (pullback (K.U a).ι).mapIso φ ≪≫ pullbackUnitIso (K.U a).ι).transition s = 1 := by
  let ρ : CechTrivialisation K M := fun a =>
    (pullback (K.U a).ι).mapIso φ ≪≫ pullbackUnitIso (K.U a).ι
  have rest {W : X.Opens} (a : K.ι) (h : W ≤ K.U a) :
      ρ.restrict h = (pullback W.ι).mapIso φ ≪≫ pullbackUnitIso W.ι := by
    rw [restrict_normalized]
    unfold ρ
    let F := pullback (X.homOfLE h)
    let aφ := (pullback (K.U a).ι).mapIso φ
    let b := pullbackUnitIso (K.U a).ι
    let d := pullbackUnitIso (X.homOfLE h)
    have square := (F.mapIso_trans aφ b)
    have norm := (congrArg (fun i => i ≪≫ d) square).trans
      ((Iso.trans_assoc (F.mapIso aφ) (F.mapIso b) d).trans
        (congrArg (fun i => F.mapIso aφ ≪≫ i) (unit_square h)))
    refine (congrArg (fun i => (restrictPullbackIsoOfLE M h).symm ≪≫ i) norm).trans ?_
    let e := pullbackComp (X.homOfLE h) (K.U a).ι ≪≫ pullbackCongr (X.homOfLE_ι h)
    change (e.app M).symm ≪≫ _ ≪≫ e.app _ ≪≫ _ = _
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    erw [reassoc_of% (e.hom.naturality φ.hom), Iso.inv_hom_id_app_assoc]
    rfl
  change ρ.transition s = 1
  unfold transition transitionSection
  erw [rest, rest, Iso.symm_self_id, unitAutSection_refl]

theorem transition_reduces_to_one (g : Y ⟶ X) [IsAffineHom g] (σ : CechTrivialisation K M)
    (φ : (pullback g).obj M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (adapted : σ.comap g = fun a =>
      (pullback ((K.preimage g).U a).ι).mapIso φ ≪≫ pullbackUnitIso ((K.preimage g).U a).ι)
    (s : K.Idx 1) : (g.app (K.inter s)).hom (σ.transition s) = 1 := by
  have eq := comap_transition g K M σ s
  erw [adapted, global_transition] at eq
  have iso : IsIso (homOfLE ((K.preimage_inter g s).le)) :=
    ⟨homOfLE ((K.preimage_inter g s).ge), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  apply (ConcreteCategory.bijective_of_isIso
    (Y.presheaf.map (homOfLE ((K.preimage_inter g s).le)).op)).1
  exact eq.symm.trans (map_one (Y.presheaf.map (homOfLE ((K.preimage_inter g s).le)).op).hom).symm

end Scheme.Modules.CechTrivialisation

namespace SmallExtension

private theorem lift_scalar {R S : Type*} [CommRing R] [CommRing S]
    (p : R →+* S) (surj : Function.Surjective p) (nil : RingHom.ker p ^ 2 = ⊥)
    (u : S) (hu : IsUnit u) : ∃ x : Rˣ, p x = u := by
  obtain ⟨a, rfl⟩ := surj u
  obtain ⟨b, inv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨c, rfl⟩ := surj b
  have mem : a * c - 1 ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, inv, sub_self]
  have hnil : IsNilpotent (a * c - 1) := by
    refine ⟨2, ?_⟩
    have h := Ideal.mul_mem_mul mem mem
    rw [← pow_two (RingHom.ker p), nil, Ideal.mem_bot] at h
    exact (pow_two _).trans h
  have unit := hnil.isUnit_add_one
  rw [sub_add_cancel] at unit
  exact ⟨(isUnit_of_mul_isUnit_left unit).unit, rfl⟩

private theorem linearize {R : Type*} [CommRing R] (x y z : R)
    (mul : z * x = y) (sq : (z - 1) * (x - 1) = 0) :
    (x - 1) + -(y - 1) + (z - 1) = 0 := by
  linear_combination mul - sq

open Scheme.Modules
open CategoryTheory.Limits in
theorem exists_isPicDeformationCocycle_of_cechTrivialisation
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
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ (SheafOfModules.unit (J :=
      _root_.Opens.grothendieckTopology (X₀ : TopCat)) X₀.ringCatSheaf)) :
    ∃ w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain
      (𝒰.preimage i) 1,
      IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w ∧
      ∀ ξ : Module.Dual (ResidueField B₁) V,
        (OModulePresheaf.unit fk).d (𝒰.preimage i) 1 (w ξ) = 0 := by
  classical
  have nil : RingHom.ker π ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, ← hsmall]
    exact Ideal.mul_mono_right hI
  have sections := f.ker_app_of_closed_baseChange f₀ g (CommRingCat.ofHom π) hg hπ
  have square (U : X.Opens) (aff : IsAffineOpen U) : RingHom.ker (g.app U).hom ^ 2 = ⊥ := by
    rw [sections U aff, CommRingCat.hom_ofHom, ← Ideal.map_pow, nil, Ideal.map_bot]
  let ρ : CechTrivialisation (𝒰.preimage g) ((Scheme.Modules.pullback g).obj M) := fun a =>
    (Scheme.Modules.pullback ((𝒰.preimage g).U a).ι).mapIso φ₀ ≪≫ pullbackUnitIso
      ((𝒰.preimage g).U a).ι
  choose x lift using fun a => lift_scalar (g.app (𝒰.U a)).hom
    (f.surjective_app_of_closed_baseChange f₀ g (CommRingCat.ofHom π) hg hπ _ (𝒰.isAffineOpen a))
    (square _ (𝒰.isAffineOpen a)) _ (isUnit_unitAutSection ((𝒰.preimage g).U a)
      (((τ.comap g) a).symm ≪≫ ρ a))
  obtain ⟨σ, ratio, transition⟩ := τ.exists_forall_transition_eq_mul_mul
    (fun a => ↑(x a)) (fun a => ↑((x a)⁻¹)) (fun a => (x a).val_inv)
  have adapted : σ.comap g = ρ := by
    funext a
    have eq := CechTrivialisation.ratio_comap g τ σ a
    erw [ratio, lift] at eq
    have same := unitAutSection_injective _ eq
    have eqFrame := congrArg (Iso.trans ((τ.comap g) a)) same
    erw [Iso.self_symm_id_assoc, Iso.self_symm_id_assoc] at eqFrame
    exact eqFrame
  let δ (s : 𝒰.Idx 1) := σ.transition s - 1
  have mem (s : 𝒰.Idx 1) : δ s ∈ RingHom.ker (g.app (𝒰.inter s)).hom := by
    rw [RingHom.mem_ker, show δ s = σ.transition s - 1 from rfl, map_sub, map_one,
      CechTrivialisation.transition_reduces_to_one g σ φ₀ adapted s, sub_self]
  have diag : IsAffineHom (Limits.pullback.diagonal (terminal.from X)) := by
    rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  have aff {n} (s : 𝒰.Idx n) : IsAffineOpen (𝒰.inter s) :=
    IsAffineOpen.iInf fun j => 𝒰.isAffineOpen _
  have laws {n} (s : 𝒰.Idx n) := isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
    V ι f fk i _ _ ((𝒰.preimage_inter i s).le)
  choose reading valid using fun s : 𝒰.Idx 1 => (laws s).2.2.2.2.2 (δ s) (by
    let := algebraOfHom f (𝒰.inter s)
    have h := mem s
    rw [sections _ (aff s)] at h
    rw [hιI]
    exact h)
  refine ⟨LinearMap.pi reading, ⟨τ, (fun a => ↑(x a)), (fun a => ↑((x a)⁻¹)),
    (fun a => (x a).val_inv), lift, fun s => ?_⟩, fun ξ => ?_⟩
  · rw [← transition s]
    exact valid s
  funext t
  let val (j : Fin 3) := (X.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒰.U t.val j)).op).hom
    (δ (𝒰.face t j))
  have vanishes (j : Fin 3) : val j ∈ RingHom.ker (g.app (𝒰.inter t)).hom := by
    let p := (homOfLE (CechCochains.inter_le_omit 𝒰.U t.val j)).op
    have natural := congrArg (fun m => m.hom (δ (𝒰.face t j))) (g.naturality p)
    erw [RingHom.mem_ker]
    refine natural.trans ?_
    erw [CommRingCat.comp_apply, show (g.app (𝒰.inter (𝒰.face t j))).hom
      (δ (𝒰.face t j)) = 0 from mem _, map_zero]
    rfl
  have add : val 0 + -val 1 + val 2 = 0 := by
    have sq := Ideal.mul_mem_mul (vanishes 2) (vanishes 0)
    have hker := square _ (aff t)
    rw [pow_two] at hker
    erw [hker, Ideal.mem_bot] at sq
    unfold val δ at sq ⊢
    erw [map_sub, map_one, map_sub, map_one] at sq
    erw [map_sub, map_one, map_sub, map_one, map_sub, map_one]
    exact linearize _ _ _ (σ.transition_face_mul_eq t) sq
  have face (j : Fin 3) := (laws (𝒰.face t j)).2.2.2.2.1 _ _ _ _
    (CechCochains.inter_le_omit 𝒰.U t.val j) (CechCochains.inter_le_omit (𝒰.preimage i).U t.val j)
    ((𝒰.preimage_inter i t).le) (valid (𝒰.face t j))
  obtain ⟨zero, plus, _, neg, _, _⟩ := laws t
  have sum := plus _ _ _ _ (plus _ _ _ _ (face 0) (neg _ _ (face 1))) (face 2)
  unfold val at add
  erw [add] at sum
  have same := IsFibreReading.eq_of_isFibreReading_of_flat V ι hι f fk i hi _
    (aff t) _ ((𝒰.preimage_inter i t).le) 0 _ _ sum zero
  rw [OModulePresheaf.d_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 from rfl,
    pow_zero, pow_one, neg_one_sq, one_zsmul, neg_one_zsmul]
  exact DFunLike.congr_fun same ξ

end SmallExtension
end AlgebraicGeometry
