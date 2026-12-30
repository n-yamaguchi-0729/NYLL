/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Equiv

/-! # Projectivity for the diagonal tensor action -/

public section

namespace JannsenWingberg

open Representation
open scoped MonoidAlgebra TensorProduct

/-- An equivariant retraction makes the smaller representation projective over the group algebra
when the larger representation is projective. -/
theorem projective_of_intertwining_retract {R G U₁ U₂ : Type*} [CommRing R] [Group G]
    [AddCommMonoid U₁] [Module R U₁] [AddCommMonoid U₂] [Module R U₂]
    {ρ : Representation R G U₁} {σ : Representation R G U₂}
    [Module.Projective R[G] σ.asModule] (i : ρ.IntertwiningMap σ) (r : σ.IntertwiningMap ρ)
    (h : ∀ x, r (i x) = x) : Module.Projective R[G] ρ.asModule := by
  let i₀ := IntertwiningMap.equivLinearMapAsModule ρ σ i
  let r₀ := IntertwiningMap.equivLinearMapAsModule σ ρ r
  exact Module.Projective.of_split i₀ r₀ (LinearMap.ext h)

private theorem projective_of_representationEquiv {R G U₁ U₂ : Type*} [CommRing R] [Group G]
    [AddCommMonoid U₁] [Module R U₁] [AddCommMonoid U₂] [Module R U₂]
    {ρ : Representation R G U₁} {σ : Representation R G U₂}
    [Module.Projective R[G] σ.asModule] (e : ρ.Equiv σ) :
    Module.Projective R[G] ρ.asModule :=
  projective_of_intertwining_retract (ρ := ρ) (σ := σ)
    e.toIntertwiningMap e.symm.toIntertwiningMap (fun x => e.symm_apply_apply x)

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private theorem finsuppAction_apply (ρ : Representation R G V) (ι : Type*)
    (g : G) (f : ι →₀ V) (i : ι) : ρ.finsupp ι g f i = ρ g (f i) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_apply]
  | add f h hf hh => simp only [map_add, add_apply, hf, hh]
  | single j v =>
    by_cases h : j = i
    · subst j
      rw [finsupp_single, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [finsupp_single, Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h, map_zero]

section Finite

variable [Finite G]

private noncomputable def regularTensorUntwist (σ : Representation R G W) :
    ((leftRegular R G).tprod σ).Equiv ((leftRegular R G).tprod (trivial R G W)) := by
  classical
  let c : (R[G] ⊗[R] W) ≃ₗ[R] G → W :=
    (TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv R) (LinearEquiv.refl R W)).trans
      ((TensorProduct.finsuppLeft R R R W G).trans
        ((Finsupp.mapRange.linearEquiv (TensorProduct.lid R W)).trans
          (Finsupp.linearEquivFunOnFinite R W G)))
  have hc (a : R[G]) (b : W) (x : G) : c (a ⊗ₜ[R] b) x = a.coeff x • b := by
    change TensorProduct.lid R W (TensorProduct.finsuppLeft R R R W G (a.coeff ⊗ₜ[R] b) x) = _
    rw [TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul]
  have hCoord (τ : Representation R G W) (g : G) (z : R[G] ⊗[R] W) (x : G) :
      c (((leftRegular R G).tprod τ) g z) x = τ g (c z (g⁻¹ * x)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [tprod_apply, TensorProduct.map_tmul, hc, hc, map_smul]
      rw [show leftRegular R G = ofMulAction R G G from rfl, coeff_ofMulAction]
      rfl
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  let coordinateTwist : (G → W) ≃ₗ[R] (G → W) :=
    LinearEquiv.piCongrRight fun x : G =>
      LinearMap.GeneralLinearGroup.generalLinearEquiv R W (σ.asGroupHom x⁻¹)
  let e := c.trans (coordinateTwist.trans c.symm)
  have he (z : R[G] ⊗[R] W) (x : G) : c (e z) x = σ x⁻¹ (c z x) := by
    change c (c.symm (coordinateTwist (c z))) x = _
    rw [c.apply_symm_apply]
    rfl
  refine Representation.Equiv.mk e fun g => LinearMap.ext fun z => ?_
  change e (((leftRegular R G).tprod σ) g z) =
    ((leftRegular R G).tprod (trivial R G W)) g (e z)
  apply c.injective
  funext x
  rw [he, hCoord, hCoord, he]
  change σ x⁻¹ (σ g (c z (g⁻¹ * x))) = σ (g⁻¹ * x)⁻¹ (c z (g⁻¹ * x))
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv]

private noncomputable def regularTensorTrivialFree (β : Type*) (b : Module.Basis β R W) :
    ((leftRegular R G).tprod (trivial R G W)).Equiv (free R G β) := by
  let eW : W ≃ₗ[R] R[β] := b.repr.trans (MonoidAlgebra.coeffLinearEquiv R).symm
  let eBasis : ((leftRegular R G).tprod (trivial R G W)).Equiv
      ((leftRegular R G).tprod (trivial R G R[β])) :=
    Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl _ _) eW) fun _ =>
      TensorProduct.ext' fun _ _ => rfl
  exact eBasis.trans (leftRegularTensorTrivialIsoFree β)

private noncomputable def finsuppRepresentationEquiv {ρ : Representation R G V}
    {σ : Representation R G W} (e : ρ.Equiv σ) (ι : Type*) :
    (ρ.finsupp ι).Equiv (σ.finsupp ι) :=
  Representation.Equiv.mk (Finsupp.mapRange.linearEquiv e.toLinearEquiv) fun g => by
    apply LinearMap.ext
    intro f
    apply Finsupp.ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_apply, finsuppAction_apply]
    exact IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (f i)

private noncomputable def freeFinsuppCurry (ι β : Type*) :
    ((free R G β).finsupp ι).Equiv (free R G (ι × β)) :=
  Representation.Equiv.mk (Finsupp.curryLinearEquiv R).symm fun g => by
    apply LinearMap.ext
    intro f
    ext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.curryLinearEquiv_symm_apply_apply,
      finsuppAction_apply]

private noncomputable def freeTensorEquiv (ι β : Type*) (σ : Representation R G W)
    (b : Module.Basis β R W) : ((free R G ι).tprod σ).Equiv (free R G (ι × β)) := by
  let eRegular := (regularTensorUntwist σ).trans
    (regularTensorTrivialFree (G := G) β b)
  exact (finsuppTensorLeft (leftRegular R G) σ ι).trans
    ((finsuppRepresentationEquiv eRegular ι).trans (freeFinsuppCurry ι β))

private theorem freeTensor_projective (ι β : Type*) (σ : Representation R G W)
    (b : Module.Basis β R W) :
    Module.Projective R[G] (((free R G ι).tprod σ).asModule) := by
  let δ := free R G (ι × β)
  have hp : Module.Projective R[G] δ.asModule :=
    Module.Projective.of_basis (freeAsModuleBasis R G (ι × β))
  exact @projective_of_representationEquiv R G ((ι →₀ R[G]) ⊗[R] W) ((ι × β) →₀ R[G])
    _ _ _ _ _ _ ((free R G ι).tprod σ) δ hp (freeTensorEquiv ι β σ b)

/-- If the first factor is projective over the group algebra and the second is free over
the base ring, their diagonal tensor product is projective over the group algebra. -/
theorem projective_tprod_of_free_right (ρ : Representation R G V) (σ : Representation R G W)
    [Module.Projective R[G] ρ.asModule] [Module.Free R W] :
    Module.Projective R[G] (ρ.tprod σ).asModule := by
  let τ := free R G V
  let r : τ.IntertwiningMap ρ := freeLift ρ (id : V → V)
  let f := IntertwiningMap.equivLinearMapAsModule τ ρ r
  have hf : Function.Surjective f := by
    intro v
    refine ⟨Finsupp.single (ρ.asModuleEquiv v) (MonoidAlgebra.single 1 1), ?_⟩
    change freeLift ρ (id : V → V)
        (Finsupp.single (ρ.asModuleEquiv v) (MonoidAlgebra.single 1 1)) =
      ρ.asModuleEquiv v
    rw [freeLift_single_single, map_one, one_apply_eq_self, one_smul]
    rfl
  obtain ⟨i₀, hi₀⟩ := Module.projective_lifting_property f LinearMap.id hf
  let i := (IntertwiningMap.equivLinearMapAsModule ρ τ).symm i₀
  have hi (x : V) : r (i x) = x := DFunLike.congr_fun hi₀ x
  let : Module.Projective R[G] (τ.tprod σ).asModule :=
    freeTensor_projective V _ σ (Module.Free.chooseBasis R W)
  refine projective_of_intertwining_retract
    (U₁ := V ⊗[R] W) (U₂ := (V →₀ R[G]) ⊗[R] W)
    (ρ := ρ.tprod σ) (σ := τ.tprod σ) (i.rTensor σ) (r.rTensor σ) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul v w => simp only [IntertwiningMap.rTensor_apply, hi]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A base-free first factor and a group-algebra-projective second factor give a projective
diagonal tensor product. -/
theorem projective_tprod_of_free_left (ρ : Representation R G V) (σ : Representation R G W)
    [Module.Free R V] [Module.Projective R[G] σ.asModule] :
    Module.Projective R[G] (ρ.tprod σ).asModule := by
  let : Module.Projective R[G] (σ.tprod ρ).asModule := projective_tprod_of_free_right σ ρ
  exact projective_of_representationEquiv
    (U₁ := V ⊗[R] W) (U₂ := W ⊗[R] V)
    (ρ := ρ.tprod σ) (σ := σ.tprod ρ) (Representation.TensorProduct.comm ρ σ)

end Finite

end JannsenWingberg
