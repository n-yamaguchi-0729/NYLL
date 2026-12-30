/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ext
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionMemMapRangeIsFibreReading
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingEqZero
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.TransitionEqMulMul
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsoUnit

public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionSubMemRangeD

/-! # Killing an exact infinitesimal transition

Lift a primitive on each individual chart. The two resulting corrections
are inverse units because products of fibre readings vanish.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
universe u

namespace AlgebraicGeometry.SmallExtension
open Scheme.TwoAffineOpenCover Scheme.Modules

theorem IsFibreReading.mul_eq_zero
    {B k : Type u} [CommRing B] [Field k]
    {V : Type u} [AddCommGroup V] [Module k V] [Module B V] {ι : V →ₗ[B] B}
    {X Z : Scheme.{u}} {f : X ⟶ Spec (.of B)} {fk : Z ⟶ Spec (.of k)} {i : Z ⟶ X}
    {U : X.Opens} {W : Z.Opens} {hW : W ≤ i ⁻¹ᵁ U} {x y : Γ(X, U)}
    {a b : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W}
    (hx : IsFibreReading V ι f fk i U W hW x a) (hy : IsFibreReading V ι f fk i U W hW y b)
    (nil : ∀ v w, ι v * ι w = 0) : x * y = 0 := by
  let := algebraOfHom f U
  obtain ⟨_, v, p, rfl, _⟩ := hx
  obtain ⟨_, w, q, rfl, _⟩ := hy
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, nil, map_zero, zero_mul]

theorem nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (g : X₀ ⟶ X) [IsAffineHom g]
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom
      i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain
      (𝒰.preimage i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w)
    (hcob : ∀ ξ : Module.Dual (ResidueField B₁) V,
      w ξ ∈ LinearMap.range ((OModulePresheaf.unit fk).d (𝒰.preimage i) 0)) :
    Nonempty (M ≅ SheafOfModules.unit X.ringCatSheaf) := by
  classical
  obtain ⟨τ, _, read⟩ := hw.adapted
  have nil (v w : V) : ι v * ι w = 0 := by
    have mem (x : V) : ι x ∈ RingHom.ker π := by
      have h : ι x ∈ LinearMap.range ι := ⟨x, rfl⟩
      rw [hιI] at h
      exact h
    have prod := Ideal.mul_mem_mul (mem v) (hI (mem w))
    rw [hsmall, Ideal.mem_bot] at prod
    exact prod
  let K := 𝒰.preimage i
  let F := OModulePresheaf.unit fk
  let d := F.d K 0
  obtain ⟨θ, lift⟩ := Module.projective_lifting_property d.rangeRestrict
    (w.codRestrict (LinearMap.range d) hcob) d.surjective_rangeRestrict
  have primitive (ξ) : d (θ ξ) = w ξ := congrArg Subtype.val (LinearMap.congr_fun lift ξ)
  let vertex (a : K.ι) : K.Idx 0 := ⟨fun _ => a, fun x y h =>
    False.elim (h.ne ((Fin.eq_zero x).trans (Fin.eq_zero y).symm))⟩
  have le (a : K.ι) : K.U a ≤ K.inter (vertex a) := le_iInf fun _ => le_rfl
  let chart (a : K.ι) := (F.res (le a)).comp
    ((LinearMap.proj (R := ResidueField B₁) (φ := fun t : K.Idx 0 => F.obj (K.inter t))
      (vertex a)).comp θ)
  choose x _mem valid using fun a : 𝒰.ι =>
    exists_mem_map_range_and_isFibreReading_of_isAffineOpen V ι f fk i hi
      (𝒰.U a) (𝒰.isAffineOpen a) (K.U a) le_rfl le_rfl (chart a)
  obtain ⟨σ, _, transition⟩ := τ.exists_forall_transition_eq_mul_mul
    (fun a => 1 - x a) (fun a => 1 + x a) (by
      intro a
      have sq := (valid a).mul_eq_zero (valid a) nil
      linear_combination -sq)
  have diag : IsAffineHom (Limits.pullback.diagonal (terminal.from X)) := by
    rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  apply σ.nonempty_iso_unit_of_forall_transition_eq_one
  intro s
  let y (j : Fin 2) := (X.presheaf.map (homOfLE (𝒰.inter_le s j)).op).hom (x (s.val j))
  have res (j : Fin 2) := (isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
    V ι f fk i (𝒰.U (s.val j)) (K.U (s.val j)) le_rfl).2.2.2.2.1 _ _ _ _
      (𝒰.inter_le s j) (K.inter_le s j) (𝒰.preimage_inter i s).le (valid (s.val j))
  obtain ⟨_, plus, _, neg, _, _⟩ :=
    isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
    V ι f fk i _ _ (𝒰.preimage_inter i s).le
  have total := plus _ _ _ _ (plus _ _ _ _ (read s) (res 0)) (neg _ _ (res 1))
  have face (t : K.Idx 0) (h : K.inter s ≤ K.inter t) (a : K.ι) (ha : t.val 0 = a)
      (sub : K.inter s ≤ K.U a) (ξ) :
      F.res h (θ ξ t) = F.res sub (chart a ξ) := by
    have eq : t = vertex a := Subtype.ext (funext fun j =>
      (congrArg t.val (Fin.eq_zero j)).trans ha)
    subst t
    exact (F.res_res sub (le a) _).symm
  let proj := LinearMap.proj (R := ResidueField B₁) (φ := fun t : K.Idx 1 => F.obj (K.inter t)) s
  have cancel : proj.comp w + (F.res (K.inter_le s 0)).comp (chart (s.val 0)) +
      -((F.res (K.inter_le s 1)).comp (chart (s.val 1))) = 0 := by
    ext ξ
    change w ξ s + F.res (K.inter_le s 0) (chart (s.val 0) ξ) +
      -F.res (K.inter_le s 1) (chart (s.val 1) ξ) = 0
    rw [← primitive]
    unfold d
    erw [OModulePresheaf.d_apply F K 0 (θ ξ) s, Fin.sum_univ_two,
      face (K.face s 0) _ (s.val 1) rfl (K.inter_le s 1),
      face (K.face s 1) _ (s.val 0) rfl (K.inter_le s 0)]
    change (1 : ℤ) • F.res (K.inter_le s 1) (chart (s.val 1) ξ) +
      (-1 : ℤ) • F.res (K.inter_le s 0) (chart (s.val 0) ξ) +
      F.res (K.inter_le s 0) (chart (s.val 0) ξ) +
      -F.res (K.inter_le s 1) (chart (s.val 1) ξ) = 0
    rw [one_zsmul, neg_one_zsmul]
    abel
  erw [cancel] at total
  have aff : IsAffineOpen (𝒰.inter s) := IsAffineOpen.iInf fun j => 𝒰.isAffineOpen _
  have vanish := IsFibreReading.eq_zero_of_isFibreReading_zero_of_flat V ι f fk i hi _ aff _
    (𝒰.preimage_inter i s).le (𝒰.preimage_inter i s).ge _ total
  rw [transition, map_add, map_sub, map_one, map_one]
  change τ.transition s * (1 + y 0) * (1 - y 1) = 1
  have p : (τ.transition s - 1) * y 0 = 0 := (read s).mul_eq_zero (res 0) nil
  have q : (τ.transition s - 1) * y 1 = 0 := (read s).mul_eq_zero (res 1) nil
  have r : y 0 * y 1 = 0 := (res 0).mul_eq_zero (res 1) nil
  change τ.transition s - 1 + y 0 + -y 1 = 0 at vanish
  linear_combination vanish + p - q - τ.transition s * r

end AlgebraicGeometry.SmallExtension
