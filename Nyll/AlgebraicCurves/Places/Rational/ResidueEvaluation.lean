/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ConstantRetraction
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.PrimitiveNormalization

/-! # Computing polynomial evaluations in a residue field -/

@[expose] public section

open scoped Polynomial

namespace ValuationSubring

variable {K E T B : Type*} [Field K] [Field E] [Field T] [Field B] [Algebra K E]

/-- A field map inducing the given inclusion of valuation rings reflects units. -/
theorem isLocalHom_of_extension {A : ValuationSubring E} {O : ValuationSubring T}
    (f : E →+* T) (hf : ∀ c, f c ∈ O ↔ c ∈ A)
    (i : A →+* O) (hi : ∀ a : A, (i a : T) = f a) : IsLocalHom i := by
  have eq : O.comap f = A := by
    ext c
    exact hf c
  subst A
  have e : i = O.comapHom f := RingHom.ext fun a => Subtype.ext (hi a)
  rw [e]
  exact O.isLocalHom_comapHom f

/-- If constants represent all residue classes, the image of any integral element
can be computed using the prescribed action on constants. -/
theorem residue_eq_constant (A : ValuationSubring E)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    {O : ValuationSubring T} (i : A →+* O) (hi : IsLocalHom i) (ρ : O →+* B)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (j : K →+* B) (hj : ∀ k, ρ (i ⟨algebraMap K E k, hKA k⟩) = j k) (a : A) :
    ρ (i a) = j (A.constantResidueRetraction hKA hArat a) := by
  rw [← hj, ← sub_eq_zero, ← map_sub, ← map_sub, ← RingHom.mem_ker, hker]
  apply (IsLocalRing.mem_maximalIdeal _).mpr
  intro u
  refine (IsLocalRing.mem_maximalIdeal _).mp ?_ (hi.map_nonunit _ u)
  rw [A.valuation_lt_one_iff]
  exact A.constantResidueRetraction_spec hKA hArat a

/-- Compare evaluation followed by a homomorphism to a polynomial map
followed by evaluation in a rational function field. -/
theorem eval₂_eq_ratFunc {R S : Type*} [CommRing R] [CommRing S]
    (i : R →+* S) (x : S) (ρ : S →+* B) (σ : R →+* K) (j : RatFunc K →+* B)
    (hc : ∀ a, ρ (i a) = j (algebraMap K (RatFunc K) (σ a)))
    (hx : ρ x = j RatFunc.X) (p : R[X]) :
    ρ (Polynomial.eval₂RingHom i x p) =
      j (algebraMap K[X] (RatFunc K) (p.map σ)) := by
  have e : ρ.comp (Polynomial.eval₂RingHom i x) =
      (j.comp (algebraMap K[X] (RatFunc K))).comp (Polynomial.mapRingHom σ) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, hc]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X, hx]
  exact DFunLike.congr_fun e p

theorem normalizePolynomial (A : ValuationSubring E) {p : E[X]} (hp : p ≠ 0) :
    ∃ (c : E) (P : A[X]), c ≠ 0 ∧ p = Polynomial.C c * P.map (algebraMap A E) ∧
      ∃ n, P.coeff n = 1 := by
  obtain ⟨P, n, hn, coeff, e, _⟩ := A.exists_lift_with_unit_coefficient_of_ne_zero hp
  refine ⟨_, P, hn, ?_, n, coeff⟩
  change p = Polynomial.C (p.coeff n) * P.map A.subtype
  rw [e, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hn, Polynomial.C_1, one_mul]

omit [Algebra K E] in
theorem map_ne_zero_of_coeff_one {A : ValuationSubring E} (σ : A →+* K)
    {P : A[X]} (hp : ∃ n, P.coeff n = 1) : P.map σ ≠ 0 := by
  obtain ⟨n, hn⟩ := hp
  exact fun eq => one_ne_zero (show (1 : K) = 0 from by
    rw [← map_one σ, ← hn, ← Polynomial.coeff_map, eq, Polynomial.coeff_zero])

omit [Algebra K E] in
/-- Normalize numerator and denominator independently. The two normalized
polynomials evaluate to units. The remaining scalar is integral and can
be included in the numerator. -/
theorem exists_primitive_fraction (A : ValuationSubring E) {O : ValuationSubring T}
    (e : RatFunc E →+* T) (hO : ∀ a, e (algebraMap E (RatFunc E) a) ∈ O ↔ a ∈ A)
    (ι : A[X] →+* O) (hi : ∀ p, (ι p : T) =
      e (algebraMap E[X] (RatFunc E) (p.map (algebraMap A E))))
    (ρ : O →+* B) (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (σ : A →+* K) (j : RatFunc K →+* B)
    (hr : ∀ p, ρ (ι p) = j (algebraMap K[X] (RatFunc K) (p.map σ)))
    (m : RatFunc E) (G : O) (hG : (G : T) = e m) (hn : ρ G ≠ 0) :
    ∃ p q : A[X], p.map σ ≠ 0 ∧ q.map σ ≠ 0 ∧ G * ι q = ι p := by
  have nz : m ≠ 0 := by
    intro hm
    rw [hm, map_zero] at hG
    exact hn ((congrArg ρ (show G = 0 from Subtype.ext hG)).trans (map_zero ρ))
  obtain ⟨c, P, hc, hp, hP⟩ := A.normalizePolynomial (RatFunc.num_ne_zero nz)
  obtain ⟨d, Q, hd, hq, hQ⟩ := A.normalizePolynomial (RatFunc.denom_ne_zero m)
  have unit (p : A[X]) (h : p.map σ ≠ 0) : IsUnit (ι p) := by
    by_contra bad
    have mem := (IsLocalRing.mem_maximalIdeal _).mpr bad
    rw [← hker, RingHom.mem_ker, hr] at mem
    exact (map_ne_zero j).mpr (RatFunc.algebraMap_ne_zero h) mem
  have u := unit P (map_ne_zero_of_coeff_one σ hP)
  have v := unit Q (map_ne_zero_of_coeff_one σ hQ)
  have scale : (G : T) * (ι Q : T) = e (algebraMap E (RatFunc E) (c / d)) * (ι P : T) := by
    rw [hG, hi, hi, ← map_mul, ← map_mul]
    apply congrArg e
    conv_lhs => rw [← RatFunc.num_div_denom m, hp, hq]
    rw [map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_div₀]
    have hQ' : Q.map (algebraMap A E) ≠ 0 := map_ne_zero_of_coeff_one _ hQ
    rw [mul_div_mul_comm, mul_assoc, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hQ')]
  have mem : c / d ∈ A := by
    apply (hO _).mp
    have a : (ι P : T) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
    rw [← mul_inv_cancel_right₀ a (e (algebraMap E (RatFunc E) (c / d))), ← scale]
    exact O.mul_mem _ _ (O.mul_mem _ _ G.property (ι Q).property)
      (Submonoid.inv_mem_of_isUnit u)
  let p := Polynomial.C (⟨c / d, mem⟩ : A) * P
  have eq : G * ι Q = ι p := by
    apply Subtype.ext
    change (G : T) * (ι Q : T) = (ι p : T)
    rw [scale, hi p, hi P]
    unfold p
    rw [Polynomial.map_mul, Polynomial.map_C, map_mul, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul,
      show algebraMap A E (⟨c / d, mem⟩ : A) = c / d from rfl]
  refine ⟨p, Q, ?_, map_ne_zero_of_coeff_one _ hQ, eq⟩
  intro zero
  have h := hr p
  rw [← eq, map_mul, zero, map_zero, map_zero] at h
  exact (mul_ne_zero hn (v.map ρ).ne_zero) h

end ValuationSubring
