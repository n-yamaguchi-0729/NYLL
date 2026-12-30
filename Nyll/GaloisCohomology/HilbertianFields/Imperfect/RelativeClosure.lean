/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.HilbertPoint

/-!
# Relative algebraic closure at the transformed point

Every algebraic element has a Frobenius iterate separable over the base.
At the transformed Hilbert point that iterate belongs to the field of
parameters, and the Frobenius root criterion removes the iterate.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Filter Imperfect

variable {K E ι I : Type*} [Field K] [Field E] [Algebra K E]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- A Hilbert point whose field of parameters is closed under Frobenius
roots generates a relatively algebraically closed field. -/
theorem IsHilbertPoint.mem_of_isAlgebraic {x : ι → E} (hx : IsHilbertPoint K x)
    (hr : ∀ z : E, z ^ p ∈ adjoin K (Set.range x) → z ∈ adjoin K (Set.range x))
    (z : E) (hz : IsAlgebraic (adjoin K (Set.range x)) z) :
    z ∈ adjoin K (Set.range x) := by
  let A := adjoin K (Set.range x)
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨n, g, hg, he⟩ := Polynomial.exists_separable_of_irreducible p
    (minpoly.irreducible hz.isIntegral) (expChar_pos K p).ne'
  have hsep : IsSeparable A (z ^ p ^ n) := by
    apply hg.of_dvd
    apply minpoly.dvd
    rw [← Polynomial.expand_aeval, he, minpoly.aeval]
  have hm : z ^ p ^ n ∈ A := hx.mem _ hsep
  clear he hsep
  induction n with
  | zero =>
    rw [pow_zero, pow_one] at hm
    exact hm
  | succ n ih =>
    rw [pow_succ, pow_mul] at hm
    exact ih (hr _ hm)

/-- The tuple `aᵢ^p + b * uᵢ^p` obtained from two blocks of a Hilbert point
generates a relatively algebraically closed subfield of the ultrapower,
as long as `b` is outside the Frobenius image. -/
theorem IsHilbertPoint.mem_adjoin_linearValue_of_isAlgebraic
    {D : Ultrafilter I} {x : ι ⊕ ι → Germ D.toFilter K} (hx : IsHilbertPoint K x)
    {b : K} (hb : ∀ c : K, c ^ p ≠ b) (z : Germ D.toFilter K)
    (hz : IsAlgebraic (adjoin K (Set.range (Imperfect.linearValue (x ^ p) b))) z) :
    z ∈ adjoin K (Set.range (Imperfect.linearValue (x ^ p) b)) := by
  have hy := hx.frobenius p
  exact (hy.linearValue b).mem_of_isAlgebraic p
    (fun _ ↦ mem_adjoin_linearValue_of_pow_mem p hy.independent hb) z hz

end HilbertianFields
