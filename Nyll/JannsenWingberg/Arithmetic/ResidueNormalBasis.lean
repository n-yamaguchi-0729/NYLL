/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.RepresentationTheory.Equiv
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.AlgebraTower

/-! # Normal-basis coefficients for the residue-field action -/

public section

namespace JannsenWingberg.Arithmetic

open Representation
open scoped MonoidAlgebra

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- A normal basis identifies the natural action of the Galois group of a finite
extension with the regular representation over its base field. -/
noncomputable def galoisNormalBasisModuleEquiv :
    K[Gal(L/K)] ≃ₗ[K[Gal(L/K)]] (ofDistribMulAction K Gal(L/K) L).asModule := by
  let ρ := ofDistribMulAction K Gal(L/K) L
  let b := IsGalois.normalBasis K L
  let e := (MonoidAlgebra.coeffLinearEquiv K).trans b.repr.symm
  let f := (leftRegularMapEquiv ρ).symm (b 1)
  have hf : f.toLinearMap = e.toLinearMap := by
    ext g
    change f (.single g 1) = b.repr.symm (Finsupp.single g 1)
    rw [leftRegularMapEquiv_symm_single, b.repr_symm_single_one]
    exact (IsGalois.normalBasis_apply g).symm
  let f' := IntertwiningMap.equivLinearMapAsModule _ _ f
  have hf' : Function.Bijective f' := by
    change Function.Bijective f.toLinearMap
    rw [hf]
    exact e.bijective
  exact (ofMulActionSelfAsModuleEquiv (k := K) (G := Gal(L/K))).symm.trans
    (LinearEquiv.ofBijective f' hf')

variable (F : Type*) [Field F] [Algebra F K] [Algebra F L] [IsScalarTower F K L]
  [SMulCommClass Gal(L/K) F L]

/-- A normal basis remains a free group-algebra module after restricting the
scalars further. A basis of the fixed field gives the multiplicity of the regular action. -/
theorem galoisNormalBasis_moduleFree_restrictScalars :
    Module.Free F[Gal(L/K)] (ofDistribMulAction F Gal(L/K) L).asModule := by
  classical
  let ρ := ofDistribMulAction F Gal(L/K) L
  let b := Module.Free.chooseBasis F K
  let c := IsGalois.normalBasis K L
  let B := b.smulTower c
  let ι := Module.Free.ChooseBasisIndex F K
  let e : (ι →₀ F[Gal(L/K)]) ≃ₗ[F] L :=
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv F)).trans
      ((Finsupp.curryLinearEquiv F).symm.trans B.repr.symm)
  have he (i : ι) (g : Gal(L/K)) : e (.single i (.single g 1)) = b i • c g := by
    simp only [e, LinearEquiv.trans_apply, Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_single, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    change B.repr.symm (Finsupp.uncurry (.single i (.single g 1))) = _
    rw [Finsupp.uncurry_single, B.repr_symm_single_one, Module.Basis.smulTower_apply]
  let f : (free F Gal(L/K) ι).IntertwiningMap ρ :=
    ⟨e.toLinearMap, fun g => by
      ext i h
      change e (free F Gal(L/K) ι g (.single i (.single h 1))) = g (e (.single i (.single h 1)))
      rw [free_single_single, he, he, map_smul]
      exact congrArg ((b i) • ·) (by
        rw [show c (g * h) = (g * h) (c 1) from IsGalois.normalBasis_apply (g * h),
          show c h = h (c 1) from IsGalois.normalBasis_apply h]
        rfl)⟩
  let f' := IntertwiningMap.equivLinearMapAsModule _ _ f
  have hf' : Function.Bijective f' := e.bijective
  exact Module.Free.of_equiv' (free_asModule_free F Gal(L/K) ι) (LinearEquiv.ofBijective f' hf')

end JannsenWingberg.Arithmetic
