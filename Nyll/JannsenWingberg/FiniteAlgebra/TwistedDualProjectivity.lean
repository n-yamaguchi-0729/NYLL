/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.HyperbolicRepresentation
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Twisted duality for finite projective group-algebra coefficients -/

public section

namespace Representation

open scoped MonoidAlgebra

section Free

variable {k G : Type*} [CommRing k] [Group G] (τ : Representation k G k)

/-- In the regular basis scaled by the character values, the twisted dual of
a finite free group-algebra module is again that free module. -/
noncomputable def freeTwistedDualEquiv [Finite G] (η : G →* kˣ)
    (hτ : ∀ g x, τ g x = (η g : k) * x) (I : Type*) [Finite I] :
    (free k G I).Equiv ((free k G I).linHom τ) := by
  classical
  let F := I →₀ k[G]
  let coord : F ≃ₗ[k] (I × G →₀ k) :=
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv k)).trans
      (Finsupp.curryLinearEquiv k).symm
  let b : Module.Basis (I × G) k F := Finsupp.basisSingleOne.map coord.symm
  let w (i : I × G) := η i.2
  let c := b.unitsSMul w
  let e := (b.equiv c (_root_.Equiv.refl (I × G))).trans b.toDualEquiv
  have hb (i : I) (g : G) : b (i, g) = Finsupp.single i (.single g 1) := by
    apply coord.injective
    change coord (coord.symm (Finsupp.single (i, g) 1)) = _
    rw [coord.apply_symm_apply]
    change _ = Finsupp.uncurry (Finsupp.mapRange (MonoidAlgebra.coeffLinearEquiv k)
      (map_zero _) (Finsupp.single i (.single g (1 : k))))
    rw [Finsupp.mapRange_single, MonoidAlgebra.coeffLinearEquiv_apply,
      MonoidAlgebra.coeff_single, Finsupp.uncurry_single]
  have hfree (g : G) (i : I × G) :
      free k G I g (b i) = b (i.1, g * i.2) := by
    obtain ⟨i, j⟩ := i
    rw [hb, free_single_single, hb]
  have hEval (i j : I × G) :
      e (b i) (b j) = if i = j then (η i.2 : k) else 0 := by
    change b.toDualEquiv (b.equiv c (_root_.Equiv.refl (I × G)) (b i)) (b j) = _
    rw [Module.Basis.equiv_apply]
    change b.toDualEquiv (b.unitsSMul w i) (b j) = _
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply]
    change (η i.2 : k) * b.dualBasis i (b j) = _
    rw [b.dualBasis_apply_self]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
  refine Representation.Equiv.mk e fun g => b.ext fun i => b.ext fun j => ?_
  change e (free k G I g (b i)) (b j) = τ g (e (b i) (free k G I g⁻¹ (b j)))
  rw [hfree, hfree, hEval, hEval, hτ]
  let t := _root_.Equiv.prodCongr (_root_.Equiv.refl I) (_root_.Equiv.mulLeft g)
  have hidx : (i.1, g * i.2) = j ↔ i = (j.1, g⁻¹ * j.2) :=
    (t.eq_symm_apply).symm
  by_cases h : (i.1, g * i.2) = j
  · rw [ite_eq_left h, ite_eq_left (hidx.mp h), map_mul, Units.val_mul]
  · rw [ite_eq_right h, ite_eq_right (mt hidx.mpr h), mul_zero]

end Free

variable {k G : Type*} [Field k] [Group G] (τ : Representation k G k)
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

/-- Precomposition by an intertwining map acts on twisted duals. -/
def IntertwiningMap.linHomMapRight {ρ : Representation k G V} {σ : Representation k G W}
    (f : ρ.IntertwiningMap σ) : (σ.linHom τ).IntertwiningMap (ρ.linHom τ) := by
  refine ⟨f.toLinearMap.dualMap, fun g => ?_⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change τ g (x (σ g⁻¹ (f y))) = τ g (x (f (ρ g⁻¹ y)))
  exact congrArg (fun z => τ g (x z)) (DFunLike.congr_fun (f.isIntertwining' g⁻¹) y).symm

/-- The actual twisted dual of a finite projective group-algebra module is projective. -/
theorem projective_linHom_of_projective [Finite G] [Finite V] (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] (η : G →* kˣ)
    (hτ : ∀ g x, τ g x = (η g : k) * x) :
    Module.Projective k[G] (ρ.linHom τ).asModule := by
  let I := ρ.asModule
  let : Finite I := Finite.of_equiv V ρ.asModuleEquiv.symm.toEquiv
  let F := free k G I
  let e := finsuppLEquivFreeAsModule k G I
  obtain ⟨s, hs⟩ := (Module.projective_def (R := k[G]) (P := I)).mp inferInstance
  let u : I →ₗ[k[G]] F.asModule := e.toLinearMap.comp s
  let v : F.asModule →ₗ[k[G]] I :=
    (Finsupp.linearCombination k[G] id).comp e.symm.toLinearMap
  have huv (x : I) : v (u x) = x := (congrArg (Finsupp.linearCombination k[G] id)
    (e.symm_apply_apply (s x))).trans (hs x)
  let u' := (IntertwiningMap.equivLinearMapAsModule ρ F).symm u
  let v' := (IntertwiningMap.equivLinearMapAsModule F ρ).symm v
  let : Module.Free k[G] F.asModule := free_asModule_free k G I
  let d := freeTwistedDualEquiv τ η hτ I
  let : Module.Projective k[G] (F.linHom τ).asModule :=
    JannsenWingberg.projective_of_intertwining_retract d.symm.toIntertwiningMap
      d.toIntertwiningMap d.apply_symm_apply
  apply JannsenWingberg.projective_of_intertwining_retract
    (IntertwiningMap.linHomMapRight τ v') (IntertwiningMap.linHomMapRight τ u')
  intro φ
  apply LinearMap.ext
  intro x
  change φ (v' (u' x)) = φ x
  exact congrArg φ (huv (ρ.asModuleEquiv.symm x))

end Representation
