/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteLevelKummerKernelPullback
public import Nyll.EtaleCohomology.Classical.FiniteLevelKummerKernelReduction

/-!
# The adic Kummer boundary

Use the compatible roots of unity over the base field to express the Kummer
boundaries in the cyclic coefficients of NYLL. These maps on H¹(Gₘ) are defined
for arbitrary schemes, so in particular restriction to a divisor needs no
dominance assumption.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

/-- The Kummer connecting homomorphism in cyclic coordinates at level `r`. -/
def finiteKummerBoundary (r : ℕ) :
    Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+ finiteLevelCohomology X ℓ r 2 :=
  (finiteLevelKummerCohomologyEquiv c ℓ hℓ r 2).symm.toAddMonoidHom.comp
    (Sheaf.H.δ (etaleKummerComplex_shortExact X
      (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))
      (etaleKummerExponentUnit_of_base c
        (by simpa only [Nat.cast_pow] using hℓ.pow (r + 1)))) 1 2 rfl)

private theorem finiteKummerBoundary_eq_kernel (r : ℕ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    finiteKummerBoundary c ℓ hℓ r a =
      (finiteLevelKummerH1QuotientEquivH2Kernel c ℓ hℓ r (QuotientAddGroup.mk a)).val :=
  (finiteLevelKummerH1QuotientEquivH2Kernel_mk_val c ℓ hℓ r a).symm

/-- Changing back to μ-coefficients gives the actual connecting morphism. -/
theorem finiteKummerBoundary_kummer (r : ℕ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    finiteLevelKummerCohomologyEquiv c ℓ hℓ r 2 (finiteKummerBoundary c ℓ hℓ r a) =
      Sheaf.H.δ (etaleKummerComplex_shortExact X
        (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))
        (etaleKummerExponentUnit_of_base c
          (by simpa only [Nat.cast_pow] using hℓ.pow (r + 1)))) 1 2 rfl a :=
  (finiteLevelKummerCohomologyEquiv c ℓ hℓ r 2).apply_symm_apply _

/-- Reduction of a Kummer boundary is the next boundary of the same class. -/
theorem finiteKummerBoundary_reduction (r : ℕ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    finiteLevelReduction X ℓ r 2 (finiteKummerBoundary c ℓ hℓ (r + 1) a) =
      finiteKummerBoundary c ℓ hℓ r a := by
  have h := congrArg Subtype.val
    (finiteLevelKummerH1QuotientEquivH2Kernel_reduction c ℓ hℓ r (QuotientAddGroup.mk a))
  rw [finiteLevelKummerH2KernelReduction_val, ellPowerKummerH1QuotientReduction_mk] at h
  rw [finiteKummerBoundary_eq_kernel, finiteKummerBoundary_eq_kernel]
  exact h

/-- The integral Kummer homomorphism to the inverse limit of H². -/
def integralKummerBoundary :
    Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+ ellAdicCohomology X ℓ 2 where
  toFun a := ⟨fun r => finiteKummerBoundary c ℓ hℓ r a,
    fun r => finiteKummerBoundary_reduction c ℓ hℓ r a⟩
  map_zero' := Subtype.ext (funext fun r => map_zero (finiteKummerBoundary c ℓ hℓ r))
  map_add' a b := Subtype.ext (funext fun r => map_add (finiteKummerBoundary c ℓ hℓ r) a b)

/-- The rational first Chern homomorphism on étale H¹(Gₘ). -/
def rationalKummerBoundary :
    Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+ rationalEllAdicCohomology ℓ X 2 where
  toFun a := (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] integralKummerBoundary c ℓ hℓ a
  map_zero' := by
    rw [map_zero, TensorProduct.tmul_zero]
    rfl
  map_add' a b := by
    rw [map_add, TensorProduct.tmul_add]
    rfl

/-- Naturality of the integral boundary for any morphism over the field. -/
theorem integralKummerBoundary_pullback (f : Y ⟶ X)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    ellAdicCohomologyPullback ℓ f 2 (integralKummerBoundary c ℓ hℓ a) =
      integralKummerBoundary (f ≫ c) ℓ hℓ (etaleMultiplicativeGroupCohomologyPullback f 1 a) := by
  apply ellAdicCohomology_ext Y ℓ 2
  intro r
  have h := congrArg Subtype.val
    (finiteLevelKummerH1QuotientEquivH2Kernel_pullback f c ℓ hℓ r (QuotientAddGroup.mk a))
  rw [finiteLevelKummerH2KernelPullback_val, etaleKummerH1QuotientPullback_mk] at h
  change finiteLevelCohomologyPullback ℓ f r 2 (finiteKummerBoundary c ℓ hℓ r a) =
    finiteKummerBoundary (f ≫ c) ℓ hℓ r (etaleMultiplicativeGroupCohomologyPullback f 1 a)
  rw [finiteKummerBoundary_eq_kernel, finiteKummerBoundary_eq_kernel]
  exact h

/-- Restriction of a rational first Chern class along an arbitrary morphism. -/
theorem rationalKummerBoundary_pullback (f : Y ⟶ X)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    rationalEllAdicCohomologyPullback ℓ f 2 (rationalKummerBoundary c ℓ hℓ a) =
      rationalKummerBoundary (f ≫ c) ℓ hℓ (etaleMultiplicativeGroupCohomologyPullback f 1 a) :=
  congrArg (fun z : ellAdicCohomology Y ℓ 2 => (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] z)
    (integralKummerBoundary_pullback c ℓ hℓ f a)

end EtaleCohomology
