/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluationReduction
public import Nyll.JannsenWingberg.FiniteAlgebra.ZModReductionKernel
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # The actual coefficient reduction on integral continuous H1 -/

public section

open ClassFieldTower.ProP ProCGroups.FiniteAlgebra

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] continuousH1ZModModule

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The original valuewise coefficient reduction, with its additive structure. -/
@[expose] def reduceZModCharacterAddHom {m n : ℕ} (h : m ∣ n) :
    ContinuousH1ZMod (p := n) (G := G) →+ ContinuousH1ZMod (p := m) (G := G) where
  toFun := reduceZModCharacter h
  map_zero' := by
    apply ContinuousAddMonoidHom.ext
    intro g
    change ZMod.castHom h (ZMod m) (0 : ZMod n) = 0
    exact map_zero _
  map_add' := by
    intro a b
    apply ContinuousAddMonoidHom.ext
    intro g
    change ZMod.castHom h (ZMod m) (a g + b g) =
      ZMod.castHom h (ZMod m) (a g) + ZMod.castHom h (ZMod m) (b g)
    exact map_add _ _ _

/-- The actual mod-m reduction has kernel equal to the k-annihilator
of the same continuous characters with values in Z/(m*k). -/
theorem reduceZModCharacter_eq_zero_iff_nsmul_zero
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (z : ContinuousH1ZMod (p := m * k) (G := G)) :
    reduceZModCharacter (dvd_mul_right m k) z = 0 ↔ k • z = 0 := by
  constructor
  · intro h
    apply ContinuousAddMonoidHom.ext
    intro g
    have hg : ZMod.castHom (dvd_mul_right m k) (ZMod m) (z g) = 0 :=
      congrArg (fun c : ContinuousH1ZMod (p := m) (G := G) => c g) h
    change (k • z) g = 0
    rw [ContinuousAddMonoidHom.nsmul_apply]
    exact (zmod_reduction_eq_zero_iff_nsmul_zero m k hm hk (z g)).mp hg
  · intro h
    apply ContinuousAddMonoidHom.ext
    intro g
    have hg := congrArg (fun c : ContinuousH1ZMod (p := m * k) (G := G) => c g) h
    change (k • z) g = 0 at hg
    rw [ContinuousAddMonoidHom.nsmul_apply] at hg
    exact (zmod_reduction_eq_zero_iff_nsmul_zero m k hm hk (z g)).mpr hg

/-- Given free coordinates on these actual characters, the reduction kernel
is exactly the m-fold multiples in that same H1 module. -/
theorem reduceZModCharacter_eq_zero_iff_exists_nsmul
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) {ι : Type*}
    (e : (ι → ZMod (m * k)) ≃ₗ[ZMod (m * k)]
      ContinuousH1ZMod (p := m * k) (G := G))
    (z : ContinuousH1ZMod (p := m * k) (G := G)) :
    reduceZModCharacter (dvd_mul_right m k) z = 0 ↔
      ∃ w : ContinuousH1ZMod (p := m * k) (G := G), m • w = z := by
  rw [reduceZModCharacter_eq_zero_iff_nsmul_zero m k hm hk]
  constructor
  · exact exists_nsmul_eq_of_mul_nsmul_eq_zero m k hm hk e z
  · rintro ⟨w, hw⟩
    rw [← hw, ← mul_nsmul]
    exact ZModModule.char_nsmul_eq_zero (n := m * k) w

end JannsenWingberg.Arithmetic
