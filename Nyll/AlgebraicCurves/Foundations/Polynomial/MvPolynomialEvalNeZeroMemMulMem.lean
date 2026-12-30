/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialEvalNeZeroMemMulMemFinrankPieceSupEqMacaulayPow
public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialMemSpanLinearMulMem
public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialRelationMemSpanLinear

/-! # Persistence of injectivity for a general hyperplane

A degree-preserving lift of the equation of a section serves two purposes. It preserves
the quotient dimensions in high degrees and turns relations modulo the equation into
actual syzygies. Projection onto the original generators then descends the linear
presentation from the smaller quotient.
-/

@[expose] public section

universe u

namespace AlgebraicCurves.Foundations.Polynomial.Proofs.MacaulaySuccessorNonvanishing.GotzRegW2

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed (W)
open MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span.GotzRegD
  (exists_eq_sum_mul_of_span)
open MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span.GotzRegB
  (lowRelations exists_hom_coeffs)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type u} [Field L] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) L
local notation "H" => homogeneousSubmodule (Fin (n + 1)) L

theorem Ik_mono {I I' : Ideal P} (h : I ≤ I') (d : ℕ) : W n L I d ≤ W n L I' d :=
  fun x hx => h (show x.val ∈ I from hx)

theorem finrank_piece_eq_of_Ik_eq {I I' : Ideal P} {d : ℕ} (h : W n L I d = W n L I' d) :
    Module.finrank L (piece I d) = Module.finrank L (piece I' d) :=
  (Submodule.quotEquivOfEq _ _ h).finrank_eq

/-- The degree-`d` generators of an ideal as an ambient polynomial subspace. -/
noncomputable def Jk (J : Ideal P) (d : ℕ) : Submodule L P :=
  (J.restrictScalars L) ⊓ H d

scoped instance finite_Jk (J : Ideal P) (d : ℕ) : Module.Finite L ↥(Jk J d) :=
  Module.Finite.of_injective (Submodule.inclusion (show Jk J d ≤ H d from inf_le_right))
    (Submodule.inclusion_injective _)

private theorem basisSpan {ι : Type} {U : Submodule L P} (b : Module.Basis ι L U) :
    Submodule.span L (Set.range fun i => (b i : P)) = U := by
  have mapped := congrArg (Submodule.map U.subtype) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at mapped
  exact mapped

variable {m : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) L))
  (gen : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)

include gen in
theorem homogeneous_of_gen : ∀ p ∈ J, ∀ i : ℕ, MvPolynomial.homogeneousComponent i p ∈ J := by
  rcases gen with ⟨s, deg, rfl⟩
  exact homogeneousComponent_mem_span s (fun x hx => ⟨_, deg x hx⟩)

include gen in
theorem span_range_eq {ι : Type} (b : Module.Basis ι L ↥(Jk J m)) :
    Ideal.span (Set.range fun i => (b i : P)) = J := by
  let T := Set.range fun i => (b i : P)
  have inc : Jk J m ≤ (Ideal.span T).restrictScalars L := by
    rw [← basisSpan b]
    exact Submodule.span_le.mpr fun _ h => Ideal.subset_span h
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact (b i).property.1
  · obtain ⟨s, deg, eq⟩ := gen
    refine le_trans eq.le (Ideal.span_le.mpr fun p hp => inc ?_)
    exact ⟨show p ∈ J from eq.symm ▸ Ideal.subset_span hp, deg p hp⟩

theorem isHomogeneous_linearForm (a : Fin (n + 1) → L) :
    (∑ i, C (a i) * X i : P).IsHomogeneous 1 :=
  Submodule.sum_mem (H 1) fun i _ => isHomogeneous_C_mul_X (a i) i

section Presentation

variable (r : ℕ) {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) L)
  (deg : ∀ i, (F i).IsHomogeneous (r + 1))
  (ℓ : MvPolynomial (Fin (n + 1)) L) (linear : ℓ.IsHomogeneous 1)

/-- Multiples of the new equation in degree `r + 1`. -/
noncomputable def multiples : Fin (Module.finrank L ↥(H r)) → P :=
  fun j => (Module.finBasis L ↥(H r) j).val * ℓ

/-- Present the section by adjoining the equation in the same degree as the old generators. -/
noncomputable def secF : Fin (Module.finrank L ↥(H r) + g) → P :=
  Fin.append (multiples r ℓ) F

include deg linear in
theorem secF_hom : ∀ i, (secF r F ℓ i).IsHomogeneous (r + 1) := by
  refine Fin.addCases (fun j => ?_) (fun i => ?_)
  · rw [secF, Fin.append_left]
    exact IsHomogeneous.mul (Module.finBasis L ↥(H r) j).property linear
  rw [secF, Fin.append_right]
  exact deg i

include linear in
private theorem liftMultiple {j : ℕ} {p : P} (hp : p.IsHomogeneous (r + 1 + j))
    (mem : p ∈ Ideal.span {ℓ}) :
    ∃ c : Fin (Module.finrank L ↥(H r)) → P, (∀ i, (c i).IsHomogeneous j) ∧
      ∑ i, c i * multiples r ℓ i = p := by
  let b := Module.finBasis L ↥(H r)
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp mem
  have span : ∀ w : P, w.IsHomogeneous r → w ∈ Submodule.span L (Set.range fun i => (b i).val) := by
    intro w hw
    rw [basisSpan b]
    exact hw
  obtain ⟨c, hc, sum⟩ := exists_eq_sum_mul_of_span _ span j _
    (homogeneousComponent_isHomogeneous (r + j) q)
  refine ⟨c, hc, ?_⟩
  change ∑ i, c i * ((b i).val * ℓ) = q * ℓ
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [← sum, ← homogeneousComponent_mul_of_isHomogeneous_right linear,
    show 1 + (r + j) = r + 1 + j by omega, homogeneousComponent_of_mem hp, ite_eq_left rfl]

private theorem multipleMem (i : Fin (Module.finrank L ↥(H r))) :
    multiples r ℓ i ∈ Ideal.span {ℓ} :=
  Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ℓ)

include deg linear in
theorem finrank_piece_secF (j : ℕ) :
    Module.finrank L (piece (Ideal.span (Set.range (secF r F ℓ))) (r + 1 + j)) =
      Module.finrank L (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ℓ}) (r + 1 + j)) := by
  let U := Ideal.span (Set.range (secF r F ℓ))
  have old : Ideal.span (Set.range F) ≤ U := by
    refine Ideal.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd (Module.finrank L ↥(H r)) i, Fin.append_right (multiples r ℓ) F i⟩
  apply finrank_piece_eq_of_Ik_eq
  refine le_antisymm (Ik_mono (Ideal.span_le.mpr ?_) _) ?_
  · rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [secF, Fin.append_left]
      exact Ideal.mem_sup_right (multipleMem r ℓ k)
    rw [secF, Fin.append_right]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
  intro x hx
  change x.val ∈ U
  change x.val ∈ Ideal.span (Set.range F) ⊔ Ideal.span {ℓ} at hx
  obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp hx
  let d := r + 1 + j
  have split : homogeneousComponent d y + homogeneousComponent d z = x.val := by
    unfold d
    rw [← map_add, eq, homogeneousComponent_of_mem x.property, ite_eq_left rfl]
  rw [← split]
  apply U.add_mem
  · exact old (homogeneousComponent_mem_span _ (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, deg i⟩) y hy d)
  obtain ⟨c, _, sum⟩ := liftMultiple r ℓ linear (j := j)
    (homogeneousComponent_isHomogeneous d z)
    (homogeneousComponent_mem_span {ℓ} (by
      rintro p hp
      exact ⟨1, (Set.mem_singleton_iff.mp hp).symm ▸ linear⟩) z hz d)
  rw [← sum]
  exact U.sum_mem fun i _ => U.mul_mem_left _
    (Ideal.subset_span ⟨Fin.castAdd g i, Fin.append_left (multiples r ℓ) F i⟩)

private def Presented : Prop :=
  ∀ (d : ℕ) (c : Fin g → P), (∀ i, (c i).IsHomogeneous d) →
    ∑ i, c i * F i = 0 → c ∈ lowRelations F

private def PresentedMod : Prop :=
  ∀ (d : ℕ) (c : Fin g → P), (∀ i, (c i).IsHomogeneous d) →
    ∑ i, c i * F i ∈ Ideal.span {ℓ} →
    c ∈ Submodule.span P {v : Fin g → P | (∃ j ≤ 1, ∀ i, (v i).IsHomogeneous j) ∧
      ∑ i, v i * F i ∈ Ideal.span {ℓ}}

include deg linear in
private theorem project (presented : Presented (secF r F ℓ)) : PresentedMod F ℓ := by
  let π := LinearMap.funLeft P P (fun i : Fin g => Fin.natAdd (Module.finrank L ↥(H r)) i)
  let R := Submodule.span P {v : Fin g → P | (∃ j ≤ 1, ∀ i, (v i).IsHomogeneous j) ∧
      ∑ i, v i * F i ∈ Ideal.span {ℓ}}
  have bound : lowRelations (secF r F ℓ) ≤ R.comap π := by
    apply Submodule.span_le.mpr
    rintro v ⟨⟨j, small, hv⟩, sum⟩
    change π v ∈ R
    refine Submodule.subset_span ⟨⟨j, small, fun i => hv _⟩, ?_⟩
    rw [Fin.sum_univ_add] at sum
    simp only [secF, Fin.append_left, Fin.append_right] at sum
    simp only [π, LinearMap.funLeft_apply]
    rw [eq_neg_of_add_eq_zero_right sum]
    exact (Ideal.span {ℓ}).neg_mem (Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (multipleMem r ℓ i))
  intro d c hc mem
  have hom : (-∑ i, c i * F i).IsHomogeneous (r + 1 + d) := by
    rw [add_comm (r + 1)]
    exact (IsHomogeneous.sum _ _ _ fun i _ => (hc i).mul (deg i)).neg
  obtain ⟨a, ha, eq⟩ := liftMultiple r ℓ linear hom ((Ideal.span {ℓ}).neg_mem mem)
  have good : ∀ i, (Fin.append a c i).IsHomogeneous d := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]
      exact ha i
    rw [Fin.append_right]
    exact hc i
  have rel : ∑ i, Fin.append a c i * secF r F ℓ i = 0 := by
    rw [Fin.sum_univ_add]
    simp only [secF, Fin.append_left, Fin.append_right, eq, neg_add_cancel]
  have result : π (Fin.append a c) ∈ R := bound (presented d _ good rel)
  have proj : π (Fin.append a c) = c := by
    funext i
    exact Fin.append_right a c i
  exact proj ▸ result

include deg linear in
private theorem descend
    (growth : Module.finrank L (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ℓ}) (r + 1 + 1)) =
      Nat.macaulayPow (r + 1)
        (Module.finrank L (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ℓ}) (r + 1))))
    (next : ∀ (g' : ℕ) (A : Fin g' → P), (∀ i, (A i).IsHomogeneous (r + 1)) →
      Module.finrank L (piece (Ideal.span (Set.range A)) (r + 1 + 1)) =
        Nat.macaulayPow (r + 1) (Module.finrank L (piece (Ideal.span (Set.range A)) (r + 1))) →
      Module.finrank L (piece (Ideal.span (Set.range A)) (r + 1)) =
        Module.finrank L (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ℓ}) (r + 1)) →
      Presented A) : PresentedMod F ℓ := by
  apply project r F deg ℓ linear
  have first := finrank_piece_secF r F deg ℓ linear 0
  simp only [Nat.add_zero] at first
  refine next _ _ (secF_hom r F deg ℓ linear) ?_ first
  rw [finrank_piece_secF r F deg ℓ linear 1, first]
  exact growth


variable [Infinite L]

private theorem presentation (d : ℕ) :
    ∀ (g : ℕ) (A : Fin g → P), (∀ i, (A i).IsHomogeneous (r + 1)) →
      Module.finrank L (piece (Ideal.span (Set.range A)) (r + 1 + 1)) =
        Nat.macaulayPow (r + 1) (Module.finrank L (piece (Ideal.span (Set.range A)) (r + 1))) →
      Module.finrank L (piece (Ideal.span (Set.range A)) (r + 1)) = d → Presented A := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g A hA maximal rank
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · refine relation_mem_span_of_forall_isHomogeneous_mem_span n (r + 1) g L A hA ?_
      intro w hw
      obtain ⟨v, hv, eq⟩ := exists_hom_coeffs A hA (k := 0) hw (mem_of_piece_vanishes rank w hw)
      rw [← eq]
      refine Submodule.sum_mem _ fun i _ => ?_
      have coeff : C ((v i).coeff 0) = v i := by
        rw [← homogeneousComponent_zero, homogeneousComponent_of_mem (hv i), ite_eq_left rfl]
      rw [← coeff, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨G, ne, generic⟩ :=
      exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow
        n (r + 1) L (Ideal.span (Set.range A))
        ⟨Set.range A, by rintro _ ⟨i, rfl⟩; exact hA i, rfl⟩ maximal
    obtain ⟨a, good⟩ := exists_eval_ne_zero_of_ne_zero ne
    obtain ⟨regular, growth, sum⟩ := generic a good
    have drop := Nat.Macaulay.lt_of_macaulayPow_add_le sum.le (rank.symm ▸ pos)
    exact relation_mem_span_of_linear_of_forall_relation_modulo_mem_span n (r + 1) g L A hA _
      (isHomogeneous_linearForm a) regular
      (descend r A hA _ (isHomogeneous_linearForm a) growth (ih _ (drop.trans_eq rank)))

end Presentation

theorem
  _root_.MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (K : Type u) [Field K] [Infinite K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 →
      ∀ k : ℕ, m ≤ k → ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous k →
        (∑ i, C (a i) * X i) * f ∈ J → f ∈ J := by
  obtain ⟨G, ne, generic⟩ :=
    exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow n m K J hJ hmax
  refine ⟨G, ne, fun a ha => ?_⟩
  obtain ⟨regular, growth, _⟩ := generic a ha
  cases m with
  | zero =>
    rw [Nat.Macaulay.macaulayPow_zero] at hmax
    have one : (1 : MvPolynomial (Fin (n + 1)) K) ∈ J :=
      regular _ (isHomogeneous_one (Fin (n + 1)) K) (mem_of_piece_vanishes hmax _
        (by rw [mul_one]; exact isHomogeneous_linearForm a))
    intro _ _ f _ _
    simpa only [mul_one] using J.mul_mem_left f one
  | succ r =>
    let b := Module.finBasis K ↥(Jk J (r + 1))
    let A := fun i => (b i).val
    have deg : ∀ i, (A i).IsHomogeneous (r + 1) := fun i => (b i).property.2
    have eq : Ideal.span (Set.range A) = J := span_range_eq J hJ b
    rw [← eq] at regular growth ⊢
    exact mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span n (r + 1) _ K A deg _
      (isHomogeneous_linearForm a) regular
      (descend r A deg _ (isHomogeneous_linearForm a) growth (presentation r _))

end AlgebraicCurves.Foundations.Polynomial.Proofs.MacaulaySuccessorNonvanishing.GotzRegW2
