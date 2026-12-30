/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.ComplexPoints
public import Nyll.ModuliOfCurves.Comparison.Complex.SimpleBranches

/-!
# Finite fibers, separation and generic simplicity of a plane projection
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A function vanishing on a finite set but not at the chosen point. -/
theorem separate (x : ComplexPoint A) {s : Set (ComplexPoint A)} (hs : s.Finite)
    (hx : x ∉ s) : ∃ b : A, x.eval b ≠ 0 ∧ ∀ y ∈ s, y.eval b = 0 := by
  classical
  have hp (y : s) : ∃ b : A, x.eval b ≠ 0 ∧ y.val.eval b = 0 := by
    have hne : x.eval ≠ y.val.eval := fun e => hx ((ComplexPoint.ext e).symm ▸ y.property)
    obtain ⟨c, hc⟩ := DFunLike.ne_iff.mp hne
    refine ⟨c - algebraMap ℂ A (y.val.eval c), ?_, ?_⟩
    · rw [map_sub, x.eval.commutes]
      exact sub_ne_zero.mpr hc
    · rw [map_sub, y.val.eval.commutes]
      exact sub_self _
  choose b hb hk using hp
  let := hs.fintype
  refine ⟨∏ y : s, b y, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun y _ => hb y
  · intro y hy
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨y, hy⟩ : s)) (hk ⟨y, hy⟩)

variable [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]

theorem generators :
    ∃ s : Finset A, ∀ x y : ComplexPoint A, (∀ b ∈ s, x.eval b = y.eval b) → x = y := by
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := ℂ[X])
    inferInstance inferInstance
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  exact ⟨s, fun _ _ h => ComplexPoint.ext (AlgHom.ext_of_adjoin_eq_top hs fun b hb => h b hb)⟩

/-- The values of any finite generating set lie in finite sets of roots. -/
theorem finite_coord (t : ℂ) : (coord (A := A) ⁻¹' {t}).Finite := by
  classical
  obtain ⟨s, hs⟩ := generators (A := A)
  let R (b : s) := {c : ℂ | ((minpoly ℂ[X] b.val).map (evalRingHom t)).IsRoot c}
  have hr (b : s) : (R b).Finite :=
    finite_setOfPred_isRoot ((minpoly.monic (Algebra.IsIntegral.isIntegral b.val)).map _).ne_zero
  let (b : s) : Finite (R b) := (hr b).to_subtype
  let f (x : coord (A := A) ⁻¹' {t}) (b : s) : R b :=
    ⟨x.val.eval b.val, by
      have e : x.val.coord = t := x.property
      have h := x.val.root b.val
      rw [e] at h
      exact h⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective f fun x y h => ?_
  exact Subtype.ext (hs _ _ fun b hb => congrArg Subtype.val (congrFun h ⟨b, hb⟩))

variable [IsDomain A]

/-- A nonzero function on an integral curve can vanish above only finitely
many base coordinates. -/
theorem finite_zero_coords {b : A} (hb : b ≠ 0) :
    {t : ℂ | ∃ x : ComplexPoint A, x.coord = t ∧ x.eval b = 0}.Finite := by
  have h : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨p, hp, hp'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot ℂ[X] h)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (show algebraMap ℂ[X] A p ∈ Ideal.span {b} from hp)
  refine (finite_setOfPred_isRoot hp').subset ?_
  rintro _ ⟨x, rfl, hx⟩
  change p.eval x.coord = 0
  rw [← base_eval, hq, map_mul, hx, zero_mul]

variable [Module.IsTorsionFree ℂ[X] A]

/-- All but finitely many base coordinates give simple roots at every
point of the curve, for any one fixed integral element. -/
theorem finite_critical (b : A) :
    {t : ℂ | ∃ x : ComplexPoint A, x.coord = t ∧
      (((minpoly ℂ[X] b).map (evalRingHom t)).derivative).eval (x.eval b) = 0}.Finite := by
  have hi : IsIntegral ℂ[X] b := Algebra.IsIntegral.isIntegral _
  have hpos := (minpoly.natDegree_pos hi).ne'
  have hne : aeval b (minpoly ℂ[X] b).derivative ≠ 0 := by
    intro h
    exact (natDegree_derivative_lt hpos).not_ge
      (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi h) (derivative_ne_zero.mpr hpos))
  refine (finite_zero_coords hne).subset ?_
  rintro _ ⟨x, rfl, hx⟩
  refine ⟨x, rfl, ?_⟩
  rw [specialize, ← derivative_map]
  exact hx

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
