/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.MkEqDvdOrdMemTorsion
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.Logarithmic
import Mathlib.Tactic.Choose
import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
import Nyll.AlgebraicCurves.Divisors.Principal.InvSmulDEqInvSmulDPrincipalSub
import Nyll.AlgebraicCurves.Divisors.Degree.EqPowEqOrdInvSmulDEqZero
import Nyll.AlgebraicCurves.Places.Orders.MemRangeAlgebraMapOrdEqZeroAlgClosed

/-! # Logarithmic differentiation on the kernel of multiplication by p -/

@[expose] public section

open KaehlerDifferential

namespace AlgebraicCurve.Pic0

theorem exists_injective_addMonoidHom_torsion_apply_eq_inv_smul_D
    (K F : Type*) [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (t : F) (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F)
    (hdt : KaehlerDifferential.D K F t ≠ 0) :
    ∃ δ : Pic0.torsion K F p →+ Ω[F⁄K], Function.Injective δ ∧
      ∀ (x : Pic0.torsion K F p) (E : Divisor.degZero (K := K) (F := F)) (g : F),
        Pic0.mk E = (x : Pic0 K F) → g ≠ 0 →
        (∀ v : Place K F, (p : ℤ) * (E : Divisor K F) v = v.ord g) →
        δ x = g⁻¹ • KaehlerDifferential.D K F g := by
  classical
  choose E g rep nz _dvd orders using fun x : Pic0.torsion K F p =>
    exists_mk_eq_and_dvd_ord_of_mem_torsion x.property
  let L : Pic0.torsion K F p → Ω[F⁄K] := fun x => dlog K (g x)
  have evaluate (x : Pic0.torsion K F p) (A : Divisor.degZero (K := K) (F := F)) (u : F)
      (e : Pic0.mk A = x.val) (hu : u ≠ 0)
      (ord : ∀ v : Place K F, (p : ℤ) * (A : Divisor K F) v = v.ord u) :
      L x = dlog K u := by
    have relation : Pic0.mk (E x - A) = 0 := by
      change (QuotientAddGroup.mk' (degreeRelations K F)) (E x - A) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((rep x).trans e.symm)
    exact Divisor.inv_smul_D_eq_inv_smul_D_of_isPrincipal_sub K F p
      (fun _ _ h => Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed t ht h)
      _ _ ((mk_eq_zero_iff _).mp relation) _ _ (nz x) hu (fun v => (orders x v).symm) ord
  have add (x y : Pic0.torsion K F p) : L (x + y) = L x + L y := by
    refine (evaluate (x + y) (E x + E y) (g x * g y) ?_ (mul_ne_zero (nz x) (nz y)) ?_).trans
      (dlog_mul (K := K) (nz x) (nz y))
    · rw [mk_add, rep, rep]
      rfl
    · intro v
      rw [v.ord_mul (nz x) (nz y), orders, orders, AddSubgroup.coe_add,
        add_apply, mul_add]
  let δ := AddMonoidHom.mk' L add
  refine ⟨δ, ?_, evaluate⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, hu, _, eq⟩ := Divisor.exists_eq_pow_and_eq_ord_of_inv_smul_D_eq_zero
    K F p t hsep hdt (E x : Divisor K F) (g x) (nz x) (fun v => (orders x v).symm) hx
  exact Subtype.ext ((rep x).symm.trans ((mk_eq_zero_iff _).mpr ⟨u, hu, eq⟩))

theorem exists_injective_addMonoidHom_torsion_dlog
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (t : F) (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    (hsepK : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F)
    (hdt : KaehlerDifferential.D K F t ≠ 0) :
    ∃ φ : AlgebraicCurve.Pic0.torsion K F p →+ Ω[F⁄K], Function.Injective φ ∧
      ∀ c, ∃ f : F, f ≠ 0 ∧ (∀ v : AlgebraicCurve.Place K F, (p : ℤ) ∣ v.ord f) ∧
        φ c = f⁻¹ • KaehlerDifferential.D K F f := by
  obtain ⟨δ, hinj, eval⟩ :=
    exists_injective_addMonoidHom_torsion_apply_eq_inv_smul_D K F p t ht hsepK hdt
  refine ⟨δ, hinj, fun x => ?_⟩
  obtain ⟨A, g, e, hg, div, ord⟩ := exists_mk_eq_and_dvd_ord_of_mem_torsion x.property
  exact ⟨g, hg, div, eval x A g e hg fun v => (ord v).symm⟩

end AlgebraicCurve.Pic0
