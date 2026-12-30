/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.QuasiFinite.Basic
public import StacksFrontier.RingTheory.AdicCompletion.IntersectionOfMaximalIdeals

/-!
# Adic completion at a finite product of coprime ideals

A finite product of pairwise coprime ideals is their intersection. The Stacks
comparison for intersections then identifies the adic completion with the product
of the individual completions.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe uR uI

open Function

variable {R : Type uR} [CommRing R]
variable {ι : Type uI} [Fintype ι]

/-- Equality of ideals induces the canonical equivalence of their adic
completions. -/
noncomputable def adicCompletionIdealCongr
    {I J : Ideal R} (h : I = J) :
    AdicCompletion I R ≃+* AdicCompletion J R := by
  subst J
  exact RingEquiv.refl _

@[simp]
theorem adicCompletionIdealCongr_of
    {I J : Ideal R} (h : I = J) (x : R) :
    adicCompletionIdealCongr h (AdicCompletion.of I R x) =
      AdicCompletion.of J R x := by
  subst J
  rfl

theorem prod_eq_iInf_of_pairwise_isCoprime
    (J : ι → Ideal R) (hJ : Pairwise (IsCoprime on J)) : (∏ i, J i) = ⨅ i, J i := by
  classical
  simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (s := Finset.univ) (fun i _ j _ hij => hJ hij)

/-- The completion of a finite product of pairwise coprime ideals splits componentwise. -/
noncomputable def adicCompletionProdEquivPi
    (J : ι → Ideal R) (hJ : Pairwise (IsCoprime on J)) :
    AdicCompletion (∏ i, J i) R ≃+* ∀ i, AdicCompletion (J i) R :=
  (adicCompletionIdealCongr (prod_eq_iInf_of_pairwise_isCoprime J hJ)).trans <|
    RingEquiv.ofBijective
      (RingHom.pi fun i => adicCompletionMap (RingHom.id R) (⨅ j, J j) (J i)
        (by simpa only [Ideal.map_id] using iInf_le J i))
      (Stacks.AdicCompletion.bijective_adicCompletion_iInf_to_pi J hJ)

/-- The product decomposition retains the canonical image of an element in each component. -/
@[simp]
theorem adicCompletionProdEquivPi_of
    (J : ι → Ideal R) (hJ : Pairwise (IsCoprime on J))
    (x : R) (i : ι) :
    adicCompletionProdEquivPi J hJ
        (AdicCompletion.of (∏ j, J j) R x) i =
      AdicCompletion.of (J i) R x := by
  let h : (⨅ j, J j).map (RingHom.id R) ≤ J i := by
    simpa only [Ideal.map_id] using iInf_le J i
  change adicCompletionMap (RingHom.id R) (⨅ j, J j) (J i) h
    (adicCompletionIdealCongr (prod_eq_iInf_of_pairwise_isCoprime J hJ)
      (AdicCompletion.of (∏ j, J j) R x)) = _
  rw [adicCompletionIdealCongr_of]
  exact DFunLike.congr_fun (adicCompletionMap_comp_algebraMap (RingHom.id R) _ _ h) x

/-- The finite type of primes above an ideal in a finite integral extension. -/
@[reducible]
noncomputable def integralExtensionPrimesOverFintype
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Module.Finite A B]
    (p : Ideal A) : Fintype (p.primesOver B) :=
  (Algebra.QuasiFinite.finite_primesOver p).fintype

/-- The prime-power ideals occurring in the factorization of an extended
maximal ideal. -/
def integralExtensionPrimePowerFamily
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B]
    (p : Ideal A) (Q : p.primesOver B) : Ideal B :=
  Q.val ^ Q.val.ramificationIdx A

@[simp]
theorem integralExtensionPrimePowerFamily_apply
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B]
    (p : Ideal A) (Q : p.primesOver B) :
    integralExtensionPrimePowerFamily p Q =
      Q.val ^ Q.val.ramificationIdx A :=
  rfl

/-- The prime-power factors above a maximal ideal are pairwise coprime. -/
theorem integralExtensionPrimePowerFamily_pairwise
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B]
    (p : Ideal A) [p.IsMaximal] :
    Pairwise (IsCoprime on integralExtensionPrimePowerFamily (B := B) p) := by
  intro Q Q' hQQ'
  exact (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne
      (Ideal.primesOver.isMaximal Q)
      (Ideal.primesOver.isMaximal Q')
      (Subtype.coe_injective.ne hQQ'))).pow

/-- An extended nonzero maximal ideal is the product of its ramified prime-power factors. -/
theorem integralExtension_map_eq_prod_primePowerFamily
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
    [Module.Finite A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) :
    let : Fintype (p.primesOver B) :=
      integralExtensionPrimesOverFintype p
    p.map (algebraMap A B) =
      ∏ Q, integralExtensionPrimePowerFamily (B := B) p Q := by
  intro sharedOwner1
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hp]
  simpa [integralExtensionPrimePowerFamily] using
    (Finset.prod_set_coe (s := p.primesOver B)
      (f := fun P => P ^ P.ramificationIdx A)).symm

/-- For a finite integral extension of a Dedekind domain, completion along the
extension of a nonzero maximal ideal splits over the primes above it.  The
factor at `Q` is completed along `Q` to its ramification index; replacing this
power-adic completion by the `Q`-adic completion is the remaining cofinality
step. -/
noncomputable def adicCompletionIntegralExtensionEquivPi
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
    [Module.Finite A B] (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) :
    AdicCompletion (p.map (algebraMap A B)) B ≃+*
      ∀ Q : p.primesOver B,
        AdicCompletion (Q.val ^ Q.val.ramificationIdx A) B := by
  classical
  letI : Fintype (p.primesOver B) :=
    integralExtensionPrimesOverFintype p
  let J : p.primesOver B → Ideal B :=
    integralExtensionPrimePowerFamily p
  exact (adicCompletionIdealCongr
      (integralExtension_map_eq_prod_primePowerFamily p hp)).trans
    (adicCompletionProdEquivPi J
      (integralExtensionPrimePowerFamily_pairwise p))

/-- The integral-extension decomposition sends the canonical completion image
of an element to its canonical image in every prime-power factor. -/
@[simp]
theorem adicCompletionIntegralExtensionEquivPi_of
    {A : Type*} [CommRing A] [IsDomain A]
    {B : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
    [Module.Finite A B] (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (x : B) (Q : p.primesOver B) :
    adicCompletionIntegralExtensionEquivPi p hp
        (AdicCompletion.of (p.map (algebraMap A B)) B x) Q =
      AdicCompletion.of (Q.val ^ Q.val.ramificationIdx A) B x := by
  classical
  let : Fintype (p.primesOver B) :=
    integralExtensionPrimesOverFintype p
  let J : p.primesOver B → Ideal B :=
    integralExtensionPrimePowerFamily p
  change (((adicCompletionIdealCongr
      (integralExtension_map_eq_prod_primePowerFamily p hp)).trans
        (adicCompletionProdEquivPi J
          (integralExtensionPrimePowerFamily_pairwise p)))
      (AdicCompletion.of (p.map (algebraMap A B)) B x)) Q = _
  rw [RingEquiv.trans_apply, adicCompletionIdealCongr_of]
  change adicCompletionProdEquivPi J _
      (AdicCompletion.of (∏ j, J j) B x) Q = _
  rw [adicCompletionProdEquivPi_of]
  rfl

end EtaleFundamentalGroups

end
