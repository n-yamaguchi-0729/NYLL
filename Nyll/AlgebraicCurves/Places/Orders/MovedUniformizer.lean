/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Orders.MovingPlaces
public import Nyll.AlgebraicCurves.Places.Orders.FiniteSetOfOrdNeZeroFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Mathlib.NumberTheory.FunctionField

/-! # A moved uniformizer away from prescribed zeros and poles -/

public section

namespace AlgebraicCurve.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Away from the supports of finitely many principal divisors an
automorphism which is not the identity sends a unit to a uniformizer. -/
theorem exists_unit_mapped_to_uniformizer {σ : F ≃ₐ[k] F} (hσ : σ ≠ 1)
    {s : Set F} (hs : s.Finite) :
    ∃ (v : Place k F) (x : F), x ≠ 0 ∧ v.ord x = 0 ∧ v.ord (σ x) = 1 ∧
      ∀ a ∈ s, v.ord a = 0 := by
  classical
  have : HasPrincipalDivisors k (RatFunc k) := RationalFunctionField.hasPrincipalDivisors k
  have ho : (⋃ a ∈ s, {v : Place k F | v.ord a ≠ 0}).Finite := by
    apply hs.biUnion
    intro a _
    obtain rfl | ha := eq_or_ne a 0
    · exact Set.finite_empty.subset fun v hv ↦ (hv v.ord_zero).elim
    exact finite_setOf_ord_ne_zero_of_finite_extension (F := RatFunc k) ha
  let f := IsScalarTower.toAlgHom k (RatFunc k) F
  have ht : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
    fun h ↦ RatFunc.transcendental_X ((isAlgebraic_algHom_iff f f.injective).mp h)
  have := FunctionField.FiniteDimensional.adjoin_algebraMap_X (F := k) (K := F)
  obtain ⟨v, hv, hn⟩ := exists_moved_outside _ ht (inv_ne_one.mpr hσ) ho
  let w := σ⁻¹ • v
  obtain ⟨x, hx, hxv⟩ := exists_forall_ord_eq {v, w} (fun z ↦ if z = v then 0 else 1)
  have hw : w.ord x = 1 :=
    (hxv w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans (ite_eq_right hn)
  refine ⟨v, x, hx, (hxv v (Finset.mem_insert_self _ _)).trans (ite_eq_left rfl), ?_, ?_⟩
  · have h := (ord_smul σ w x).trans hw
    unfold w at h
    rwa [smul_inv_smul] at h
  intro a ha
  exact of_not_not fun h ↦ hv (Set.mem_iUnion₂.mpr ⟨a, ha, h⟩)

end AlgebraicCurve.Place
