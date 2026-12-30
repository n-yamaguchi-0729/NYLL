/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkGenericIntegral
public import Nyll.SchemeTheory.RingTheory.Reduced.IntegralPurelyInseparableLocalTensor
public import Nyll.SchemeTheory.RingTheory.Reduced.FlatTensorNilpotentKernel
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.FlatnessAndReducedness
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.NormalityAndDimension

/-!
# Irreducibility of the geometric stalk from normalization data

After tensoring with the normal extension, the stalk is local by pure
inseparability on residue fields and normal by ind-étale ascent. Its kernel
over the stalk is the nilradical by flatness, giving irreducibility.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [IsLocalRing R]
  [Field Ω] (φ : R →+* Ω) [IsLocalHom φ]

/-- The nilradical of the actual geometric stalk is prime when the base maps
integrally and locally to a normal local domain with purely inseparable residue
field and a kernel consisting of nilpotents. -/
theorem geometricStalk_nilradical_isPrime_of_integral_normal_extension
    (N : Type u) [CommRing N] [IsLocalRing N] [IsDomain N] [IsIntegrallyClosed N]
    [Algebra R N] [Algebra.IsIntegral R N] [IsLocalHom (algebraMap R N)]
    [IsPurelyInseparable (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N)]
    (hker : RingHom.ker (algebraMap R N) ≤ nilradical R) :
    (nilradical (geometricStalk (Spec.map (CommRingCat.ofHom φ)))).IsPrime := by
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  have : IsLocalHom (algebraMap R H) := geometricStalkStructureMap_isLocalHom φ
  have : Module.Flat R H := geometricStalkStructureMap_flat φ
  have : IsLocalRing (H ⊗[R] N) :=
    SchemeTheory.isLocalRing_tensorProduct_of_integral_of_purelyInseparable_residue R N H
  let e := (Algebra.TensorProduct.comm R H N).toRingEquiv
  have : IsLocalRing (N ⊗[R] H) := e.isLocalRing
  have hnormal : IsNormalRing (N ⊗[R] H) :=
    isNormalRing_of_ind_etale N _ (IsNormalRing.of_isIntegrallyClosed N)
      (geometricStalk_tensor_ind_etale φ N)
  have : IsDomain (N ⊗[R] H) := hnormal.of_isLocalRing.1
  have : IsDomain (H ⊗[R] N) := e.toMulEquiv.isDomain (N ⊗[R] H)
  let ι := algebraMap H (H ⊗[R] N)
  have : (RingHom.ker ι).IsPrime := RingHom.ker_isPrime ι
  have heq : nilradical H = RingHom.ker ι :=
    le_antisymm (nilradical_le_prime (RingHom.ker ι))
      (SchemeTheory.ker_includeLeft_le_nilradical_of_flat R N H hker)
  exact heq.symm ▸ RingHom.ker_isPrime ι

/-- The actual geometric stalk is a domain when the base embeds integrally
and locally into a normal local domain with purely inseparable residue field. -/
theorem geometricStalk_isDomain_of_integral_normal_extension
    (N : Type u) [CommRing N] [IsLocalRing N] [IsDomain N] [IsIntegrallyClosed N]
    [Algebra R N] [Algebra.IsIntegral R N] [IsLocalHom (algebraMap R N)]
    [IsPurelyInseparable (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField N)]
    (hinj : Function.Injective (algebraMap R N)) :
    IsDomain (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  have : IsReduced R := isReduced_of_injective (algebraMap R N) hinj
  have : IsReduced H := isReduced_of_ind_etale (geometricStalk_ind_etale φ)
  have hker : RingHom.ker (algebraMap R N) ≤ nilradical R := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  have hp : (nilradical H).IsPrime :=
    geometricStalk_nilradical_isPrime_of_integral_normal_extension φ N hker
  have : NoZeroDivisors H := ⟨fun {a b} hab => by
    have h : a * b ∈ nilradical H := by
      rw [hab]
      exact Ideal.zero_mem _
    exact (hp.mem_or_mem h).imp (fun ha => (mem_nilradical.mp ha).eq_zero)
      (fun hb => (mem_nilradical.mp hb).eq_zero)⟩
  exact NoZeroDivisors.to_isDomain H

end EtaleFundamentalGroups.StrictHenselian
