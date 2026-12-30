/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # Reading the scalar wedge coefficient of the ordered relation -/

public section

namespace JannsenWingberg

variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] {d : ℕ}
local notation "S" => R × R
local notation "V" => S × F
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
local notation "W" => (Fin d ⊕ P) → R

/-- In an ordered basis with the unramified coordinate preceding the cyclotomic
coordinate, projection to the scalar exterior square reads exactly the corresponding
ordered-pair coordinate. -/
theorem scalarExteriorCoordinate_eq_basisCoordinate
    (i₀ i₁ : Fin d) (hi : i₀ < i₁)
    (b : Fin d → V)
    (hb : ∀ i, (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0))
    (l : (⋀[R]^2 S) ≃ₗ[R] R)
    (hl : ∀ x y : S, l (exteriorPower.ιMulti R 2 ![x, y]) = x.1 * y.2 - y.1 * x.2)
    (L : W →ₗ[R] (V × ⋀[R]^2 V))
    (hL₁ : ∀ i, L (Pi.single (Sum.inl i) 1) = (b i, 0))
    (hL₂ : ∀ t : P, L (Pi.single (Sum.inr t) 1) =
      (0, exteriorPower.ιMulti R 2 ![b t.val.1, b t.val.2]))
    (v : W) :
    l (exteriorPower.map 2 (LinearMap.fst R S F) (L v).2) =
      v (Sum.inr ⟨(i₀, i₁), hi⟩) := by
  classical
  let t₀ : P := ⟨(i₀, i₁), hi⟩
  let k : W →ₗ[R] R := l.toLinearMap.comp
    ((exteriorPower.map 2 (LinearMap.fst R S F)).comp ((LinearMap.snd R V (⋀[R]^2 V)).comp L))
  have hPair (x y : V) :
      l (exteriorPower.map 2 (LinearMap.fst R S F) (exteriorPower.ιMulti R 2 ![x, y])) =
        x.1.1 * y.1.2 - y.1.1 * x.1.2 := by
    rw [exteriorPower.map_apply_ιMulti]
    have h : (LinearMap.fst R S F) ∘ (![x, y] : Fin 2 → V) = ![x.1, y.1] := by
      funext i
      fin_cases i <;> rfl
    rw [h, hl]
  have hK : k = LinearMap.proj (Sum.inr t₀) := by
    apply (Pi.basisFun R (Fin d ⊕ P)).ext
    intro j
    rw [Pi.basisFun_apply]
    change l (exteriorPower.map 2 (LinearMap.fst R S F) (L (Pi.single j 1)).2) =
      (Pi.single j 1 : W) (Sum.inr t₀)
    cases j with
    | inl i =>
      have hne : (Sum.inr t₀ : Fin d ⊕ P) ≠ Sum.inl i := fun h => nomatch h
      rw [hL₁ i, map_zero, map_zero, Pi.single_eq_of_ne hne]
    | inr t =>
      rw [hL₂ t, hPair]
      simp only [hb]
      have hReverse :
          (if t.val.2 = i₀ then (1 : R) else 0) * (if t.val.1 = i₁ then 1 else 0) = 0 := by
        by_cases hj₀ : t.val.2 = i₀
        · have hi₁ : t.val.1 ≠ i₁ := by
            intro h
            exact (not_lt_of_ge hi.le) (by simpa only [h, hj₀] using t.property)
          rw [ite_eq_left hj₀, ite_eq_right hi₁, mul_zero]
        · rw [ite_eq_right hj₀, zero_mul]
      rw [hReverse, sub_zero]
      by_cases hi₀ : t.val.1 = i₀
      · by_cases hj₁ : t.val.2 = i₁
        · have ht : t = t₀ := Subtype.ext (Prod.ext hi₀ hj₁)
          rw [ite_eq_left hi₀, ite_eq_left hj₁, one_mul, ht, Pi.single_eq_same]
        · have ht : t ≠ t₀ := fun h => hj₁ (congrArg (fun a : P => a.val.2) h)
          have hne : (Sum.inr t₀ : Fin d ⊕ P) ≠ Sum.inr t :=
            fun h => ht (Sum.inr.inj h).symm
          rw [ite_eq_left hi₀, ite_eq_right hj₁, mul_zero, Pi.single_eq_of_ne hne]
      · have ht : t ≠ t₀ := fun h => hi₀ (congrArg (fun a : P => a.val.1) h)
        have hne : (Sum.inr t₀ : Fin d ⊕ P) ≠ Sum.inr t :=
          fun h => ht (Sum.inr.inj h).symm
        rw [ite_eq_right hi₀, zero_mul, Pi.single_eq_of_ne hne]
  exact DFunLike.congr_fun hK v

end JannsenWingberg
