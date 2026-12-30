/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Power coordinates and the ordered exterior-square basis -/

public section

namespace JannsenWingberg

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

local notation "P" => Subtype (fun t : I × I => Prod.fst t < Prod.snd t)

private def increasingPairEquiv : P ≃ (Fin 2 ↪o I) where
  toFun t := OrderEmbedding.ofStrictMono (![t.val.1, t.val.2] : Fin 2 → I) (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim ((by decide : ¬ (0 : Fin 2) < 0) hij)
    · exact t.property
    · exact False.elim ((by decide : ¬ (1 : Fin 2) < 0) hij)
    · exact False.elim ((by decide : ¬ (1 : Fin 2) < 1) hij))
  invFun e := ⟨(e 0, e 1), e.strictMono (by decide)⟩
  left_inv t := Subtype.ext (Prod.ext rfl rfl)
  right_inv e := by
    ext i
    fin_cases i <;> rfl

private noncomputable def orderedExteriorSquareBasis (b : Module.Basis I R M) :
    Module.Basis P R (⋀[R]^2 M) :=
  (b.exteriorPower 2).reindex
    (increasingPairEquiv.trans Set.powersetCard.ofFinEmbEquiv).symm

private theorem orderedExteriorSquareBasis_apply (b : Module.Basis I R M) (t : P) :
    orderedExteriorSquareBasis b t = exteriorPower.ιMulti R 2 ![b t.val.1, b t.val.2] := by
  rw [orderedExteriorSquareBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, Equiv.trans_apply, Equiv.symm_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The coordinates indexed by the power basis and the increasing pairs are the
coordinates of the power module and the second exterior power. -/
theorem exists_powerExteriorCoordinateEquiv [Finite I]
    (b : Module.Basis I R M) :
    ∃ e : ((I ⊕ P) → R) ≃ₗ[R] (M × ⋀[R]^2 M),
      (∀ i, e (Pi.single (Sum.inl i) 1) = (b i, 0)) ∧
      ∀ t : P, e (Pi.single (Sum.inr t) 1) = (0, exteriorPower.ιMulti R 2 ![b t.val.1,
        b t.val.2]) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let a := Pi.basisFun R (I ⊕ P)
  let B := b.prod (orderedExteriorSquareBasis b)
  let e := a.equiv B (Equiv.refl _)
  refine ⟨e, ?_, ?_⟩
  · intro i
    have h := Module.Basis.equiv_apply a (Sum.inl i) B (Equiv.refl _)
    simpa [a, B, e, Module.Basis.prod_apply, Pi.basisFun_apply] using h
  · intro t
    have h := Module.Basis.equiv_apply a (Sum.inr t) B (Equiv.refl _)
    simpa [a, B, e, Module.Basis.prod_apply, Pi.basisFun_apply, orderedExteriorSquareBasis_apply]
      using h

end JannsenWingberg
