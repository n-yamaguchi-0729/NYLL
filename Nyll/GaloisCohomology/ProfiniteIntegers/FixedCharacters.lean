/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.BoundedCokernelCharacters
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicPrimaryQuotient

/-! # Invariant integral characters of fixed-point-free automorphisms -/

public section

universe u v

open Function Multiplicative

namespace ProCGroups.Abelian

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A] [T2Space A]
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type v) [Field K]
    [HasEnoughRootsOfUnity K ℓ] [TopologicalSpace (rootsOfUnity ℓ K)]
    [DiscreteTopology (rootsOfUnity ℓ K)] [Finite (A →ₜ* rootsOfUnity ℓ K)]

include K in
/-- A fixed-point-free automorphism has no invariant integral
ℓ-adic characters if there are only finitely many characters of
order dividing ℓ. -/
theorem padicCharacter_eq_one_of_fixed_eq_one
    (F : A ≃ₜ* A) (hf : ∀ x, F x = x → x = 1)
    (χ : A →ₜ* Multiplicative (PadicInt ℓ)) (hχ : ∀ a, χ (F a) = χ a)
    (a : A) : χ a = 1 := by
  let f : A →ₜ* A := ContinuousMonoidHom.ofClass F / ContinuousMonoidHom.id A
  have hi : Injective f := (injective_iff_map_eq_one f).mpr fun x hx ↦
    hf x (div_eq_one.mp hx)
  obtain ⟨N, hN, h⟩ := exists_pow_cokernel_annihilator.{u,v,0} ℓ K f hi
  have hz : N • (χ a).toAdd = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero⟩
    let r : Multiplicative (PadicInt ℓ) →ₜ* Multiplicative (ZMod (ℓ ^ m)) :=
      ⟨(PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative, PadicInt.continuous_toZModPow m⟩
    have hs (y : A) : (r.comp χ) (f y) = 1 := by
      change r (χ (F y / y)) = 1
      rw [map_div, hχ, div_self', map_one]
    have hk : (r.comp χ) a ^ (ℓ ^ m) = 1 := by
      apply toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]
    rw [map_zero, map_nsmul]
    exact congrArg toAdd (h _ (r.comp χ) hs a ⟨m, hk⟩)
  rw [nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hN)

end ProCGroups.Abelian
