/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.NonzeroDifferential
public import Nyll.AlgebraicCurves.Places.Taylor.PDigitsUnique

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Naturality of Cartier operators

Compare the two composites by subtraction. Their difference kills exact and
logarithmic terms. In a single separating coordinate these account for all
powers in a digit expansion.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential

theorem cartier_map_eq_map_cartier_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [PerfectField K] [AlgebraicCurve.IsCurveOver K F]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hsemi : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hker : ∀ f : F, C (KaehlerDifferential.D K F f) = 0)
    (hlog : ∀ f : F, C (f ^ (p - 1) • KaehlerDifferential.D K F f) = KaehlerDifferential.D K F f)
    (C' : Ω[F'⁄K'] →+ Ω[F'⁄K'])
    (hsemi' : ∀ (f : F') (ω : Ω[F'⁄K']), C' (f ^ p • ω) = f • C' ω)
    (hker' : ∀ f : F', C' (KaehlerDifferential.D K' F' f) = 0)
    (hlog' : ∀ f : F', C' (f ^ (p - 1) • KaehlerDifferential.D K' F' f) = KaehlerDifferential.D K'
      F' f) :
    ∀ ω : Ω[F⁄K], C' (KaehlerDifferential.map K K' F F' ω) = KaehlerDifferential.map K K' F F' (C
      ω) := by
  have : CharP F' p := charP_of_injective_algebraMap (algebraMap K F').injective p
  let m := KaehlerDifferential.map K K' F F'
  let δ := C'.comp m.toAddMonoidHom - m.toAddMonoidHom.comp C
  have vanishes (z : F) : δ (D K F z) = 0 := by
    change C' (m (D K F z)) - m (C (D K F z)) = 0
    unfold m
    rw [KaehlerDifferential.map_D, hker', hker, map_zero, sub_self]
  have transport (z : F) (ω : Ω[F⁄K]) :
      m (z • ω) = algebraMap F F' z • m ω :=
    (m.map_smul z ω).trans (algebraMap_smul F' z (m ω)).symm
  have semi (z : F) (ω : Ω[F⁄K]) : δ (z ^ p • ω) = algebraMap F F' z • δ ω := by
    change C' (m (z ^ p • ω)) - m (C (z ^ p • ω)) = algebraMap F F' z • (C' (m ω) - m (C ω))
    rw [transport, map_pow, hsemi', hsemi, transport, smul_sub]
  obtain ⟨t, ht⟩ := exists_D_ne_zero (K := K) (F := F)
  have kills (i : Fin p) : δ (t ^ (i : ℕ) • D K F t) = 0 := by
    by_cases last : (i : ℕ) = p - 1
    · change C' (m (t ^ (i : ℕ) • D K F t)) - m (C (t ^ (i : ℕ) • D K F t)) = 0
      rw [last, transport, map_pow, hlog]
      unfold m
      rw [KaehlerDifferential.map_D, hlog', sub_self]
    · have nonzero : (((i : ℕ) + 1 : ℕ) : F') ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F' p]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.isLt; omega)
      have h := vanishes (t ^ ((i : ℕ) + 1))
      rw [Derivation.leibniz_pow, Nat.add_sub_cancel, map_nsmul,
        ← Nat.cast_smul_eq_nsmul F'] at h
      exact (smul_eq_zero.mp h).resolve_left nonzero
  intro ω
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_finrank_eq_one IsCurveOver.finrank_kaehler ht ω
  obtain ⟨x, -, finite⟩ := hfg
  obtain ⟨a, eq, -⟩ := pDigits_existsUnique (K := K) p x ht g
  apply sub_eq_zero.mp
  change δ (g • D K F t) = 0
  rw [eq, Finset.sum_smul, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_smul, semi, kills, smul_zero]

end AlgebraicCurve
