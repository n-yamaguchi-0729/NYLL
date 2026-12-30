/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.Places.Orders.PrescribedOrders
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional

/-! # A nontrivial automorphism moves places away from any finite set -/

public section

namespace AlgebraicCurve.Place

open IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A globally regular function is algebraic over the constants, even
when the coordinate is inseparating and the constants are imperfect. -/
theorem isAlgebraic_of_forall_ord_nonneg (t : F) [FiniteDimensional k⟮t⟯ F]
    {x : F} (h : ∀ v : Place k F, 0 ≤ v.ord x) : IsAlgebraic k x := by
  apply IsIntegral.isAlgebraic
  by_contra hn
  have hx : x ∉ (integralClosure k F).toSubring := hn
  obtain ⟨V, hv, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  have hc (a : k) : algebraMap k F a ∈ V := hv ((integralClosure k F).algebraMap_mem a)
  have hp : V ≠ ⊤ := fun he ↦ hV (show x ∈ V by rw [he]; exact ValuationSubring.mem_top _)
  obtain ⟨v, rfl, _⟩ := (uniquePlace_iff_proper t V hc).mpr hp
  exact hV (v.mem_toValuationSubring_of_ord_nonneg (h v))

private theorem ord_add_one_of_positive (v : Place k F) {x : F}
    (h : 0 < v.ord x) : 1 + x ≠ 0 ∧ v.ord (1 + x) = 0 := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h.ne v.ord_zero.symm
  have ho : v.ord (1 + x) = 0 :=
    (v.ord_add_eq_of_lt one_ne_zero hx (v.ord_one.trans_lt h)).trans v.ord_one
  refine ⟨fun he ↦ ?_, ho⟩
  have h' := v.ord_eq_zero_of_isAlgebraic
    (show IsAlgebraic k x from (eq_neg_of_add_eq_zero_right he).symm ▸ isAlgebraic_one.neg)
  exact h.ne h'.symm

private theorem fixed_of_positive (t : F) [FiniteDimensional k⟮t⟯ F]
    (σ : F ≃ₐ[k] F) {s : Set (Place k F)} (hs : s.Nonempty)
    (hf : ∀ v ∉ s, σ • v = v) {x : F}
    (h : ∀ v ∈ s, 0 < v.ord x ∧ 0 < v.ord (σ x)) : σ x = x := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨hx, hx'⟩ := ord_add_one_of_positive w (h w hw).1
  have hy := (ord_add_one_of_positive w (h w hw).2).1
  have ha : IsAlgebraic k ((1 + σ x) / (1 + x)) := by
    apply isAlgebraic_of_forall_ord_nonneg t
    intro v
    have he : v.ord (1 + σ x) = v.ord (1 + x) := by
      by_cases hm : v ∈ s
      · exact (ord_add_one_of_positive v (h v hm).2).2.trans
          (ord_add_one_of_positive v (h v hm).1).2.symm
      have := ord_smul σ v (1 + x)
      rwa [hf v hm, map_add, map_one] at this
    rw [div_eq_mul_inv, v.ord_mul hy (inv_ne_zero hx), v.ord_inv, he, add_neg_cancel]
  have hd := ha.sub isAlgebraic_one
  rw [div_sub_one hx, add_sub_add_left_eq_sub] at hd
  have hz := w.ord_eq_zero_of_isAlgebraic hd
  have hv : w.VanishesAt (σ x - x) :=
    (w.vanishesAt_iff.mpr (.inr (h w hw).2)).sub (w.vanishesAt_iff.mpr (.inr (h w hw).1))
  by_contra hne
  have hp := (w.vanishesAt_iff.mp hv).resolve_left (sub_ne_zero.mpr hne)
  rw [div_eq_mul_inv, w.ord_mul (sub_ne_zero.mpr hne) (inv_ne_zero hx), w.ord_inv,
    hx', neg_zero, add_zero] at hz
  exact hp.ne hz.symm

/-- Faithfulness survives deleting any finite set of places. Weak
approximation puts both numerator and denominator near zero on the
exceptional set, so their translates by one have no exceptional orders. -/
theorem exists_moved_outside (t : F) [FiniteDimensional k⟮t⟯ F] (ht : Transcendental k t)
    {σ : F ≃ₐ[k] F} (hσ : σ ≠ 1) {s : Set (Place k F)} (hs : s.Finite) :
    ∃ v ∉ s, σ • v ≠ v := by
  classical
  by_contra! he
  have hn : Nonempty (Place k F) := by
    by_contra h
    exact ht (isAlgebraic_of_forall_ord_nonneg t fun v : Place k F ↦ (h ⟨v⟩).elim)
  let S := insert (Classical.choice hn) s
  have hS : S.Finite := hs.insert _
  have hne : S.Nonempty := Set.insert_nonempty _ _
  have hf (v : Place k F) (hv : v ∉ S) : σ • v = v :=
    he v (fun h ↦ hv (Set.mem_insert_of_mem _ h))
  apply hσ
  apply AlgEquiv.ext
  intro x
  change σ x = x
  obtain rfl | hx := eq_or_ne x 0
  · exact map_zero σ
  let T := S ∪ (fun v : Place k F ↦ σ⁻¹ • v) '' S
  have hT : T.Finite := hS.union (hS.image _)
  obtain ⟨a, ha, ho⟩ := exists_forall_ord_eq hT.toFinset (fun v ↦ 1 + |v.ord x|)
  have hp (v : Place k F) (hv : v ∈ T) : 0 < v.ord a ∧ 0 < v.ord (a * x) := by
    rw [v.ord_mul ha hx, ho v (hT.mem_toFinset.mpr hv), add_assoc]
    exact ⟨add_pos_of_pos_of_nonneg one_pos (abs_nonneg _),
      add_pos_of_pos_of_nonneg one_pos (neg_le_iff_add_nonneg.mp (neg_le_abs _))⟩
  have hi (v : Place k F) (hv : v ∈ S) :
      0 < v.ord (σ a) ∧ 0 < v.ord (σ (a * x)) := by
    have ht' := hp (σ⁻¹ • v) (.inr ⟨v, hv, rfl⟩)
    rw [← ord_smul σ (σ⁻¹ • v) a, ← ord_smul σ (σ⁻¹ • v) (a * x), smul_inv_smul] at ht'
    exact ht'
  have ea := fixed_of_positive t σ hne hf (x := a)
    (fun v hv ↦ ⟨(hp v (.inl hv)).1, (hi v hv).1⟩)
  have ex := fixed_of_positive t σ hne hf (x := a * x)
    (fun v hv ↦ ⟨(hp v (.inl hv)).2, (hi v hv).2⟩)
  rw [map_mul, ea] at ex
  exact mul_left_cancel₀ ha ex

end AlgebraicCurve.Place
