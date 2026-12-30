/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Order
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Tactic.Choose

import Nyll.SchemeTheory.Descent.DirectLimitTail
import StacksFrontier.Algebra.Module.FinitePresentation.FilteredColimitHom
import StacksFrontier.RingTheory.FinitePresentation.ModuleDescent.LinearMapDescent

/-!
# Descent of finitely presented modules and their isomorphisms

The Stacks comparison for Hom supplies eventual equality and lifts of linear maps.
Transporting a map between extended modules is functorial in the coefficient map.
Thus the two inverse identities can be descended separately and transported to
a common stage. A presentation itself descends by choosing its matrix entries there.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Module_IsDirectLimit_exists_linearEquiv_of_finitePresentation

open TensorProduct

namespace S17LFP

section Helpers

variable {R : Type*} [CommRing R] {S T : Type*} [CommRing S] [CommRing T] [Algebra R S] [Algebra
    R T]

theorem rTensor_algHom_smul (σ : S →ₐ[R] T) (Q : Type*) [AddCommGroup Q] [Module R Q]
    (b : S) (z : S ⊗[R] Q) :
    σ.toLinearMap.rTensor Q (b • z) = σ b • σ.toLinearMap.rTensor Q z := by
  rw [TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor,
    TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp]
  have eq : σ.toLinearMap ∘ₗ Algebra.lsmul R R S b =
      Algebra.lsmul R R T (σ b) ∘ₗ σ.toLinearMap :=
    LinearMap.ext fun c => map_mul σ b c
  rw [eq]

private theorem scalar_tmul {P : Type*} [AddCommGroup P] [Module R P] (s : S) (p : P) :
    s • ((1 : S) ⊗ₜ[R] p) = s ⊗ₜ[R] p := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem ext_one_tmul {P N : Type*} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N]
    {f₁ f₂ : S ⊗[R] P →ₗ[S] N} (h : ∀ p, f₁ (1 ⊗ₜ p) = f₂ (1 ⊗ₜ p)) : f₁ = f₂ := by
  refine TensorProduct.AlgebraTensorModule.ext fun s p => ?_
  exact (congrArg f₁ (scalar_tmul s p)).symm.trans
    ((f₁.map_smul s _).trans ((congrArg (s • ·) (h p)).trans
      ((f₂.map_smul s _).symm.trans (congrArg f₂ (scalar_tmul s p)))))

theorem rTensor_comp_apply_tmul (σ : S →ₐ[R] T) {P Q : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (ξ : S ⊗[R] P →ₗ[S] S ⊗[R] Q) (b : S) (p : P) :
    (σ.toLinearMap.rTensor Q ∘ₗ ξ.restrictScalars R) (b ⊗ₜ p) =
      σ b • σ.toLinearMap.rTensor Q (ξ (1 ⊗ₜ p)) := by
  change σ.toLinearMap.rTensor Q (ξ (b ⊗ₜ[R] p)) = _
  rw [← scalar_tmul b p, map_smul]
  exact rTensor_algHom_smul σ Q b _

theorem comp_rTensor_apply_tmul (σ : S →ₐ[R] T) {P N : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    (ξ : T ⊗[R] P →ₗ[T] N) (b : S) (p : P) :
    (ξ.restrictScalars R ∘ₗ σ.toLinearMap.rTensor P) (b ⊗ₜ p) = σ b • ξ (1 ⊗ₜ p) := by
  change ξ (σ b ⊗ₜ[R] p) = _
  exact (congrArg ξ (scalar_tmul (σ b) p)).symm.trans (ξ.map_smul _ _)

theorem finitePresentation_tensorProduct (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.FinitePresentation R M] [Module.FinitePresentation R N] :
    Module.FinitePresentation R (M ⊗[R] N) := by
  obtain ⟨n, m, f, g, surj, presentation⟩ := Module.FinitePresentation.exists_fin' R N
  have : Module.FinitePresentation R (M ⊗[R] (Fin n → R)) :=
    Module.FinitePresentation.of_equiv (TensorProduct.piScalarRight R R M (Fin n)).symm
  apply Module.finitePresentation_of_surjective (f.lTensor M) (LinearMap.lTensor_surjective M surj)
  have he := _root_.lTensor_exact M presentation surj
  rw [Function.Exact.linearMap_ker_eq he]
  exact Module.Finite.iff_fg.mp inferInstance

section Transport

variable {U : Type*} [CommRing U] [Algebra R U]
    {P Q W : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup W]
    [Module R P] [Module R Q] [Module R W]

/-- Extend the values on pure generators to the target scalars. -/
noncomputable def transport (σ : S →ₐ[R] T) (u : S ⊗[R] P →ₗ[S] S ⊗[R] Q) :
    T ⊗[R] P →ₗ[T] T ⊗[R] Q :=
  (σ.toLinearMap.rTensor Q ∘ₗ u.restrictScalars R ∘ₗ TensorProduct.mk R S P 1).liftBaseChange T

theorem transport_one (σ : S →ₐ[R] T) (u : S ⊗[R] P →ₗ[S] S ⊗[R] Q) (p : P) :
    transport σ u (1 ⊗ₜ[R] p) = σ.toLinearMap.rTensor Q (u (1 ⊗ₜ[R] p)) := by
  unfold transport
  simp only [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, TensorProduct.mk_apply]

theorem transport_square (σ : S →ₐ[R] T) (u : S ⊗[R] P →ₗ[S] S ⊗[R] Q)
    (v : T ⊗[R] P →ₗ[T] T ⊗[R] Q) :
    v.restrictScalars R ∘ₗ σ.toLinearMap.rTensor P =
      σ.toLinearMap.rTensor Q ∘ₗ u.restrictScalars R ↔ transport σ u = v := by
  constructor
  · intro sq
    apply ext_one_tmul
    intro p
    have h := LinearMap.congr_fun sq (1 ⊗ₜ[R] p)
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one] at h
    exact (transport_one σ u p).trans h.symm
  · rintro rfl
    apply TensorProduct.ext'
    intro b p
    rw [comp_rTensor_apply_tmul, rTensor_comp_apply_tmul, transport_one]

theorem transport_comp (σ : S →ₐ[R] T) (u : S ⊗[R] P →ₗ[S] S ⊗[R] Q)
    (v : S ⊗[R] Q →ₗ[S] S ⊗[R] W) :
    transport σ (v ∘ₗ u) = transport σ v ∘ₗ transport σ u := by
  apply ext_one_tmul
  intro p
  rw [transport_one, LinearMap.comp_apply, LinearMap.comp_apply, transport_one]
  exact (LinearMap.congr_fun ((transport_square σ v _).mpr rfl) (u (1 ⊗ₜ[R] p))).symm

theorem transport_id (σ : S →ₐ[R] T) :
    transport σ (LinearMap.id : S ⊗[R] P →ₗ[S] S ⊗[R] P) = LinearMap.id :=
  (transport_square σ _ _).mp (LinearMap.ext fun _ => rfl)

theorem transport_tower (σ : S →ₐ[R] T) (ρ : T →ₐ[R] U)
    (u : S ⊗[R] P →ₗ[S] S ⊗[R] Q) :
    transport ρ (transport σ u) = transport (ρ.comp σ) u := by
  apply ext_one_tmul
  intro p
  have comp : ρ.toLinearMap ∘ₗ σ.toLinearMap = (ρ.comp σ).toLinearMap := rfl
  rw [transport_one, transport_one, transport_one, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, comp]

end Transport

end Helpers

open Stacks.FinitePresentation.ColimitDescent

section Descent

universe u v w

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {B₀ : Type u} [CommRing B₀]
  (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra B₀ (B i)]
  (τ : ∀ i j, i ≤ j → B i →ₐ[B₀] B j) [DirectedSystem B (fun i j h => τ i j h)]
  (Bω : Type u) [CommRing Bω] [Algebra B₀ Bω] (g : ∀ i, B i →ₐ[B₀] Bω)
  (hg : ∀ i j (h : i ≤ j), (g j).comp (τ i j h) = g i)
  (hsurj : ∀ b : Bω, ∃ i x, g i x = b)
  (hzero : ∀ i (x : B i), g i x = 0 → ∃ (j : ι) (h : i ≤ j), τ i j h x = 0)
  (P Q : Type*) [AddCommGroup P] [Module B₀ P] [AddCommGroup Q] [Module B₀ Q]

omit [Nonempty ι] in
private theorem eventually_transport_eq [Module.Finite B₀ P]
    (colim : IsModuleColimit (fun i j h => τ i j h) g Q) (i : ι)
    (u v : B i ⊗[B₀] P →ₗ[B i] B i ⊗[B₀] Q) (eq : transport (g i) u = transport (g i) v) :
    ∃ j, ∃ h : i ≤ j, ∀ k (le : j ≤ k),
      transport (τ i k (h.trans le)) u = transport (τ i k (h.trans le)) v := by
  let t (i j : ι) (h : i ≤ j) := (τ i j h).toLinearMap.rTensor Q
  have : DirectedSystem B (fun i j h => (τ i j h).toLinearMap) :=
    ‹DirectedSystem B (fun i j h => τ i j h)›
  have zero (k : ι) (x : B k ⊗[B₀] Q) (e : canonMod g Q k x = 0) :
      ∃ l, ∃ h : k ≤ l, t k l h x = 0 := by
    obtain ⟨l, h, hl⟩ := colim.exists_eq_of_canonMod_eq k x 0 (e.trans (map_zero _).symm)
    exact ⟨l, h, hl.trans (map_zero _)⟩
  let input := TensorProduct.mk B₀ (B i) P 1
  obtain ⟨j, h, agree⟩ := Module.Finite.exists_le_comp_eq_of_comp_eq
    (N := fun k => B k ⊗[B₀] Q) (t := fun {i j} h => t i j h) (ι := canonMod g Q)
    (fun {i j k} a b x => DirectedSystem.map_map
      (f := fun i j h => (τ i j h).toLinearMap.rTensor Q) a b x) zero
    (u.restrictScalars B₀ ∘ₗ input) (v.restrictScalars B₀ ∘ₗ input)
    (LinearMap.ext fun p => (transport_one (g i) u p).symm.trans
      ((LinearMap.congr_fun eq _).trans (transport_one (g i) v p)))
  have stage : transport (τ i j h) u = transport (τ i j h) v := by
    apply ext_one_tmul
    intro p
    rw [transport_one, transport_one]
    exact LinearMap.congr_fun agree p
  refine ⟨j, h, fun k le => ?_⟩
  have trans : (τ j k le).comp (τ i j h) = τ i k (h.trans le) :=
    AlgHom.ext fun x => DirectedSystem.map_map (f := fun a b h => ⇑(τ a b h)) h le x
  rw [← trans, ← transport_tower, ← transport_tower, stage]

include hg hsurj hzero in
theorem _root_.Module.IsDirectLimit.exists_linearEquiv_of_finitePresentation
    [Module.FinitePresentation B₀ P] [Module.FinitePresentation B₀ Q]
    (e : Bω ⊗[B₀] P ≃ₗ[Bω] Bω ⊗[B₀] Q) :
    ∃ (i : ι) (eᵢ : B i ⊗[B₀] P ≃ₗ[B i] B i ⊗[B₀] Q),
      (e : _ →ₗ[Bω] _).restrictScalars B₀ ∘ₗ (g i).toLinearMap.rTensor P =
        (g i).toLinearMap.rTensor Q ∘ₗ (eᵢ : _ →ₗ[B i] _).restrictScalars B₀ := by
  let φ : ∀ ⦃i j : ι⦄, i ≤ j → B i →ₐ[B₀] B j := fun i j h => τ i j h
  have trans : TransitionSystem φ :=
    ⟨fun i x => DirectedSystem.map_self (f := fun i j h => ⇑(τ i j h)) x,
      fun _ _ _ a b x => DirectedSystem.map_map (f := fun i j h => ⇑(τ i j h)) a b x⟩
  have cocone : IsCoconeAlg φ g := fun i j h x => DFunLike.congr_fun (hg i j h) x
  have bij := χ_bijective_of_colimit_data φ g cocone hsurj fun i x y h => by
    obtain ⟨j, a, he⟩ := hzero i (x - y) (by rw [map_sub, h, sub_self])
    exact ⟨j, a, sub_eq_zero.mp ((map_sub (τ i j a) x y).symm.trans he)⟩
  have hp := isModuleColimit_of_χ_bijective φ g trans cocone bij P
  have hq := isModuleColimit_of_χ_bijective φ g trans cocone bij Q
  obtain ⟨i, f, hf⟩ := statement_three φ g trans cocone hq
    (inferInstance : Module.FinitePresentation B₀ P) e.toLinearMap
  obtain ⟨j, r, hr⟩ := statement_three φ g trans cocone hp
    (inferInstance : Module.FinitePresentation B₀ Q) e.symm.toLinearMap
  obtain ⟨k, hi, hj⟩ := _root_.exists_ge_ge i j
  let u := transport (τ i k hi) f
  let v := transport (τ j k hj) r
  have forward : transport (g k) u = e.toLinearMap := by
    unfold u
    rw [transport_tower, hg]
    exact (transport_square _ _ _).mp hf
  have backward : transport (g k) v = e.symm.toLinearMap := by
    unfold v
    rw [transport_tower, hg]
    exact (transport_square _ _ _).mp hr
  obtain ⟨a, ha, left⟩ := eventually_transport_eq B τ Bω g P P hp k
    (v ∘ₗ u) LinearMap.id (by
      rw [transport_comp, backward, forward, transport_id]
      exact LinearMap.ext fun x => e.symm_apply_apply x)
  obtain ⟨b, hb, right⟩ := eventually_transport_eq B τ Bω g Q Q hq k
    (u ∘ₗ v) LinearMap.id (by
      rw [transport_comp, forward, backward, transport_id]
      exact LinearMap.ext fun x => e.apply_symm_apply x)
  obtain ⟨l, al, bl⟩ := _root_.exists_ge_ge a b
  have first := left l al
  have second := right l bl
  rw [transport_comp, transport_id] at first second
  let t := τ k l (ha.trans al)
  refine ⟨l, LinearEquiv.ofLinearMap (transport t u) (transport t v) second first, ?_⟩
  apply (transport_square _ _ _).mpr
  change transport (g l) (transport (τ k l (ha.trans al)) u) = e.toLinearMap
  rw [transport_tower, hg, forward]

omit [DirectedSystem B (fun i j h => τ i j h)] in
include hg hsurj in
theorem obj (Y : Type w) [AddCommGroup Y] [Module Bω Y] [Module.FinitePresentation Bω Y] :
    ∃ (i : ι) (Pᵢ : Type u) (_ : AddCommGroup Pᵢ) (_ : Module (B i) Pᵢ),
      Module.FinitePresentation (B i) Pᵢ ∧
      Nonempty (letI := (g i).toRingHom.toAlgebra; Bω ⊗[B i] Pᵢ ≃ₗ[Bω] Y) := by
  classical
  obtain ⟨n, K, presentation, finite⟩ := Module.FinitePresentation.exists_fin Bω Y
  obtain ⟨m, relations, span⟩ := Submodule.fg_iff_exists_fin_generating_family.mp finite
  choose index value eq using fun p : Fin m × Fin n => hsurj (relations p.1 p.2)
  obtain ⟨i, upper⟩ := Finset.exists_le (Finset.univ.image index)
  have le (p) : index p ≤ i := upper _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  let rows (r : Fin m) (c : Fin n) := τ (index (r, c)) i (le _) (value (r, c))
  let N := Submodule.span (B i) (Set.range rows)
  let : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  let compare := TensorProduct.piScalarRight (B i) Bω Bω (Fin n)
  have rows_eq (r : Fin m) : compare (1 ⊗ₜ[B i] rows r) = relations r := by
    funext c
    unfold compare
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    change rows r c • (1 : Bω) = _
    rw [Algebra.smul_def, mul_one]
    exact (DFunLike.congr_fun (hg _ _ (le (r, c))) (value (r, c))).trans (eq (r, c))
  have base : (N.baseChange Bω).map compare.toLinearMap = K := by
    unfold N
    rw [Submodule.baseChange_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    have identify :
        compare.toLinearMap ∘ (TensorProduct.mk (B i) Bω (Fin n → B i) 1 ∘ rows) = relations :=
      funext rows_eq
    rw [identify, span]
  have finiteN : Module.FinitePresentation (B i) ((Fin n → B i) ⧸ N) := by
    apply Module.finitePresentation_of_surjective N.mkQ N.mkQ_surjective
    rw [Submodule.ker_mkQ]
    exact Submodule.fg_span (Set.finite_range rows)
  refine ⟨i, (Fin n → B i) ⧸ N, inferInstance, inferInstance, finiteN, ⟨?_⟩⟩
  exact TensorProduct.AlgebraTensorModule.tensorQuotientEquiv Bω (B i) Bω N ≪≫ₗ
    Submodule.Quotient.equiv (N.baseChange Bω) K compare base ≪≫ₗ presentation.symm

omit [Nonempty ι] in
include hg hsurj hzero in
theorem iso_desc_stage {i : ι} (M N : Type*) [AddCommGroup M] [Module (B i) M]
    [Module.FinitePresentation (B i) M] [AddCommGroup N] [Module (B i) N]
    [Module.FinitePresentation (B i) N]
    (e : letI := (g i).toRingHom.toAlgebra; Bω ⊗[B i] M ≃ₗ[Bω] Bω ⊗[B i] N) :
    ∃ (j : ι) (hij : i ≤ j),
      Nonempty (letI := (τ i j hij).toRingHom.toAlgebra; B j ⊗[B i] M ≃ₗ[B j] B j ⊗[B i] N) := by
  let : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  let C (k : Set.Ici i) := B k.val
  let : ∀ k : Set.Ici i, Algebra (B i) (C k) := fun k => (τ i k.val k.property).toRingHom.toAlgebra
  have : Nonempty (Set.Ici i) := ⟨⟨i, le_rfl⟩⟩
  obtain ⟨maps, legs, directed, system, _, comm, cover, vanish⟩ :=
    Module.IsDirectLimit.rebase_tail B τ Bω g hg hsurj hzero i (fun _ => rfl)
  obtain ⟨k, iso, _⟩ :=
    Module.IsDirectLimit.exists_linearEquiv_of_finitePresentation C maps Bω legs comm cover vanish M
      N e
  exact ⟨k.val, k.property, ⟨iso⟩⟩

include hg hsurj hzero in
theorem inv_desc [Module.FinitePresentation B₀ P] [Module.Invertible Bω (Bω ⊗[B₀] P)] :
    ∃ i : ι, Module.Invertible (B i) (B i ⊗[B₀] P) := by
  let X := Bω ⊗[B₀] P
  have : Module.FinitePresentation Bω (Module.Dual Bω X) :=
    Module.finitePresentation_of_projective _ _
  obtain ⟨i, D, add, scalar, fp, ⟨dual⟩⟩ := obj B τ Bω g hg hsurj (Module.Dual Bω X)
  let : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  have : IsScalarTower B₀ (B i) Bω :=
    IsScalarTower.of_algebraMap_eq fun x => ((g i).commutes x).symm
  let M := B i ⊗[B₀] P
  have := finitePresentation_tensorProduct (R := B i) D M
  let pairing : Bω ⊗[B i] (D ⊗[B i] M) ≃ₗ[Bω] Bω ⊗[B i] B i :=
    AlgebraTensorModule.distribBaseChange (B i) Bω D M ≪≫ₗ
      TensorProduct.congr dual (AlgebraTensorModule.cancelBaseChange B₀ (B i) Bω Bω P) ≪≫ₗ
      Module.Invertible.linearEquiv Bω X ≪≫ₗ (AlgebraTensorModule.rid (B i) Bω Bω).symm
  obtain ⟨j, le, ⟨iso⟩⟩ := iso_desc_stage B τ Bω g hg hsurj hzero (D ⊗[B i] M) (B i) pairing
  let : Algebra (B i) (B j) := (τ i j le).toRingHom.toAlgebra
  have : IsScalarTower B₀ (B i) (B j) :=
    IsScalarTower.of_algebraMap_eq fun x => ((τ i j le).commutes x).symm
  have : Module.Invertible (B j) (B j ⊗[B i] M) := Module.Invertible.right
    ((AlgebraTensorModule.distribBaseChange (B i) (B j) D M).symm ≪≫ₗ iso ≪≫ₗ
      AlgebraTensorModule.rid (B i) (B j) (B j))
  exact ⟨j, Module.Invertible.congr
    (AlgebraTensorModule.cancelBaseChange B₀ (B i) (B j) (B j) P)⟩

end Descent

end S17LFP

end Module_IsDirectLimit_exists_linearEquiv_of_finitePresentation
end AlgebraicCurves.Foundations.Algebra.Proofs
