/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.PartialNorm
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Algebraizing the polynomial of the sheets in a single path component
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]

variable (a : ComplexPoint A)

/-- The monic polynomial of the values of a function on one part of a fiber. -/
def componentPolynomial (b : A) (z : ℂ) : ℂ[X] :=
  ∏ y : Sheets.atPoint coord a z, (X - C (y.val.eval b))

theorem componentPolynomial_eval (b : A) (z c : ℂ) :
    (componentPolynomial a b z).eval c = partialNorm a (algebraMap ℂ A c - b) z := by
  unfold componentPolynomial partialNorm
  rw [eval_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [eval_sub, eval_X, eval_C, map_sub, y.val.eval.commutes]
  rfl

theorem componentPolynomial_degree (b : A) (z : ℂ) :
    (componentPolynomial a b z).natDegree = Nat.card (Sheets.atPoint coord a z) := by
  unfold componentPolynomial
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Nat.card_eq_fintype_card]

variable [IsDomain A] [Module.IsTorsionFree ℂ[X] A]

/-- Interpolate in the fiber coordinate. Since each specialization is
a partial norm, the resulting expression is regular on the whole curve. -/
theorem componentPolynomial_regular (b : A) {s : Set ℂ} (hs : s.Finite)
    (hc : IsCoveringMapOn (coord (A := A)) sᶜ) :
    ∃ f : A, ∀ x : ComplexPoint A, x.coord ∉ s →
      x.eval f = (componentPolynomial a b x.coord).eval (x.eval b) := by
  classical
  obtain ⟨w, hw⟩ := hs.exists_notMem
  let d := Nat.card (Sheets.atPoint coord a w)
  let I := Finset.range (d + 1)
  let v : ℕ → ℂ := Nat.cast
  have hv : Set.InjOn v I := (Nat.cast_injective (R := ℂ)).injOn
  have he (i : ℕ) : ∃ P : ℂ[X], ∀ z ∉ s, P.eval z = (componentPolynomial a b z).eval (v i) := by
    simp only [componentPolynomial_eval]
    exact polynomial_partialNorm a _ hs hc
  choose P hP using he
  refine ⟨∑ i ∈ I, algebraMap ℂ[X] A (P i) * aeval b (Lagrange.basis I v i), ?_⟩
  intro x hx
  have hn : (componentPolynomial a b x.coord).natDegree = d :=
    (componentPolynomial_degree a b x.coord).trans (Sheets.card_eq coord a hs hc finite_coord hx hw)
  have hd : (componentPolynomial a b x.coord).degree < I.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [hn, show I.card = d + 1 from Finset.card_range _]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)
  rw [map_sum, Lagrange.eq_interpolate hv hd, Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, base_eval, hP i _ hx, eval_mul, eval_C]
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

omit [Module.IsTorsionFree ℂ[X] A] in
/-- A regular function zero on the points joined to a regular point
vanishes, since this component meets every regular fiber. -/
theorem zero_of_joined {s : Set ℂ} (hs : s.Finite)
    (hc : IsCoveringMapOn (coord (A := A)) sᶜ) (ha : a.coord ∉ s)
    {f : A} (hf : ∀ x : ComplexPoint A, x.coord ∉ s → Joined a x → x.eval f = 0) :
    f = 0 := by
  by_contra h
  obtain ⟨z, hz⟩ := (hs.union (finite_zero_coords h)).exists_notMem
  have hz' : z ∉ s := fun e => hz (Or.inl e)
  have : Nonempty (Sheets.atPoint coord a a.coord) := ⟨⟨a, rfl, Joined.refl a⟩⟩
  have hpos : 0 < Nat.card (Sheets.atPoint coord a z) := by
    rw [Sheets.card_eq coord a hs hc finite_coord hz' ha]
    exact Nat.card_pos
  obtain ⟨x, hx, hax⟩ := (Nat.card_pos_iff.mp hpos).1.some
  exact hz (Or.inr ⟨x, hx, hf x (hx.symm ▸ hz') hax⟩)

/-- Any two points above regular values can be joined. A second component
would give a function zero on the first but nonzero on the second. -/
theorem joined_regular {s : Set ℂ} (hs : s.Finite)
    (hc : IsCoveringMapOn (coord (A := A)) sᶜ)
    (ha : a.coord ∉ s) (y : ComplexPoint A) (hy : y.coord ∉ s) : Joined a y := by
  by_contra h
  have hF : (Sheets.atPoint coord a y.coord).Finite :=
    (finite_coord y.coord).subset fun _ hz => hz.1
  obtain ⟨b, hb, e⟩ := separate y hF (fun hy' => h hy'.2)
  obtain ⟨f, hf⟩ := componentPolynomial_regular a b hs hc
  have hz : f = 0 := by
    apply zero_of_joined a hs hc ha
    intro x hx hax
    rw [hf x hx, componentPolynomial_eval]
    unfold partialNorm
    let u : Sheets.atPoint coord a x.coord := ⟨x, rfl, hax⟩
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    change x.eval (algebraMap ℂ A (x.eval b) - b) = 0
    rw [map_sub, x.eval.commutes]
    exact sub_self _
  have hne : (componentPolynomial a b y.coord).eval (y.eval b) ≠ 0 := by
    rw [componentPolynomial_eval]
    unfold partialNorm
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    rw [map_sub, x.val.eval.commutes, e _ x.property, sub_zero]
    exact hb
  exact hne ((hf y hy).symm.trans (hz ▸ map_zero y.eval))

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
