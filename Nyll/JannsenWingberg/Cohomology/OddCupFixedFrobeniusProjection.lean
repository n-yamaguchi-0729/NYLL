/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Nyll.JannsenWingberg.Cohomology.OddCupFixedFrobeniusCorners
import Nyll.JannsenWingberg.Cohomology.OddCupCenterCertificate
import Nyll.JannsenWingberg.Cohomology.OddCupFixedSkewTerms
import Nyll.JannsenWingberg.Cohomology.OddCupTerminalCorner

/-! # Projection certificates on the three fixed Frobenius corners -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

private theorem mul_corner (j : R[G]) (hj : IsIdempotentElem j)
    (hC : ∀ x : R[G], Commute j x) (a b : R[G]) :
    (a * j) * (b * j) = (a * b) * j := by
  rw [mul_assoc a, ← mul_assoc j, (hC b).eq, mul_assoc b, hj.eq, ← mul_assoc]

private theorem star_corner (η : G →* Rˣ) (j : R[G])
    (hC : ∀ x : R[G], Commute j x) (hS : twistedGroupAlgebraStar η j = j) (a : R[G]) :
    twistedGroupAlgebraStar η (a * j) = twistedGroupAlgebraStar η a * j := by
  rw [twistedGroupAlgebraStar_mul, hS, (hC _).eq]

/-- A scalar square relation in a corner identifies the twisted adjoint of
the projected group-basis element. -/
theorem twistedBasisStar_mul_of_cornerSquare (η : G →* Rˣ) (g : G) (j : R[G]) (a b : R)
    (h : (MonoidAlgebra.of R G g) ^ 2 * j = a • j) (hr : b * a = (η g : R)) :
    twistedGroupAlgebraStar η (MonoidAlgebra.of R G g) * j =
      b • (MonoidAlgebra.of R G g * j) := by
  let i : G →* R[G] := MonoidAlgebra.of R G
  have hu : IsUnit (i g) := ⟨i.toHomUnits g, rfl⟩
  have hProd : i g * twistedGroupAlgebraStar η (i g) = (η g : R) • (1 : R[G]) := by
    change MonoidAlgebra.single g 1 * twistedGroupAlgebraStar η (MonoidAlgebra.single g 1) = _
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one, one_mul]
  apply hu.mul_right_injective
  change i g * (twistedGroupAlgebraStar η (i g) * j) = i g * (b • (i g * j))
  rw [← mul_assoc, hProd, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, ← mul_assoc,
    ← pow_two, h, smul_smul, hr]

private theorem simpleCornerCertificate (η : G →* Rˣ) (j d w : R[G])
    (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hS : twistedGroupAlgebraStar η j = j) (hDj : d * j = d) (hWj : w * j = w)
    (half : R) (hh : half + half = 1) (hWW : w * w = j)
    (hWD : w * d + d * twistedGroupAlgebraStar η w = 0) :
    ∃ e : R[G], e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  let c := 1 - j
  let u := w + c
  have hcj : c * j = 0 := by change (1 - j) * j = 0; rw [sub_mul, one_mul, hj.eq, sub_self]
  have hcc : c * c = c := by change c * (1 - j) = c; rw [mul_sub, mul_one, hcj, sub_zero]
  have hwc : w * c = 0 := by change w * (1 - j) = 0; rw [mul_sub, mul_one, hWj, sub_self]
  have hcw : c * w = 0 := by
    change (1 - j) * w = 0
    rw [sub_mul, one_mul, (hC w).eq, hWj, sub_self]
  have huu : u * u = 1 := by
    change (w + c) * (w + c) = 1
    rw [add_mul, mul_add w, mul_add c, hWW, hwc, hcw, hcc, add_zero, zero_add]
    exact add_sub_cancel j 1
  have hS1 : twistedGroupAlgebraStar η (1 : R[G]) = 1 := by
    rw [MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one, map_one,
      Units.val_one, mul_one]
  have hSc : twistedGroupAlgebraStar η c = c := by change _ = 1 - j; rw [map_sub, hS1, hS]
  have hDc : d * c = 0 := by change d * (1 - j) = 0; rw [mul_sub, mul_one, hDj, sub_self]
  have hcD : c * d = 0 := by
    change (1 - j) * d = 0
    rw [sub_mul, one_mul, (hC d).eq, hDj, sub_self]
  have hud : u * d + d * twistedGroupAlgebraStar η u = 0 := by
    change (w + c) * d + d * twistedGroupAlgebraStar η (w + c) = 0
    rw [map_add, hSc, add_mul, mul_add, hcD, hDc, add_zero, add_zero, hWD]
  let e₀ := half • (1 + u)
  obtain ⟨hEE, hED, _, _⟩ := twistedCupProjector_certificate η d u half hh huu hud
  refine ⟨e₀ * j, ?_, ?_, ?_⟩
  · rw [mul_assoc, hj.eq]
  · rw [mul_corner j hj hC, show e₀ * e₀ = e₀ from hEE]
  have hjd : j * d = d := (hC d).eq.trans hDj
  have hD : d * (twistedGroupAlgebraStar η e₀ * j) = d * twistedGroupAlgebraStar η e₀ := by
    rw [← (hC (twistedGroupAlgebraStar η e₀)).eq, ← mul_assoc, hDj]
  rw [star_corner η j hC hS, mul_assoc e₀, hjd, hD]
  exact hED

private theorem restoreCornerScore (η : G →* Rˣ) (d j e : R[G])
    (hC : ∀ x : R[G], Commute j x) (hS : twistedGroupAlgebraStar η j = j)
    (he : e * j = e)
    (h : e * (d * j) + (d * j) * twistedGroupAlgebraStar η e = d * j) :
    e * d + d * twistedGroupAlgebraStar η e = d * j := by
  have heS := congrArg (twistedGroupAlgebraStar η) he
  rw [twistedGroupAlgebraStar_mul, hS] at heS
  have h₁ : e * (d * j) = e * d := by rw [← (hC d).eq, ← mul_assoc, he]
  have h₂ : (d * j) * twistedGroupAlgebraStar η e = d * twistedGroupAlgebraStar η e := by
    rw [mul_assoc, heS]
  rwa [h₁, h₂] at h

private theorem patch_mul (j : R[G]) (hj : IsIdempotentElem j)
    (hC : ∀ x : R[G], Commute j x) (a b : R[G]) (ha : a * j = a) (hb : b * j = b) :
    (a + (1 - j)) * (b + (1 - j)) = a * b + (1 - j) := by
  have h₁ : a * (1 - j) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
  have h₂ : (1 - j) * b = 0 := by rw [sub_mul, one_mul, (hC b).eq, hb, sub_self]
  have h₃ : (1 - j) * (1 - j) = 1 - j := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hj.eq, sub_self, sub_zero]
  rw [add_mul, mul_add a, mul_add (1 - j), h₁, h₂, h₃, add_zero, zero_add]

private theorem remainingFrobeniusCorner
    [Finite R[G]] [IsSemisimpleRing R[G]] (η : G →* Rˣ) (s v y : G)
    (jr : R[G]) (hr : IsIdempotentElem jr) (hrC : ∀ x : R[G], Commute jr x)
    (hrS : twistedGroupAlgebraStar η jr = jr) (half : R) (hh : half + half = 1)
    (h c₂ : R) (d : R[G]) (hdU : IsUnit d) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let S := twistedGroupAlgebraStar η
    let z := MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)
    let zi := MonoidAlgebra.single (s ^ 2)⁻¹ (↑(η s) : R)
    let α := (z - zi) * jr
    (∀ x : R[G], Commute α x) → IsUnit (α + (1 - jr)) →
    (∀ x : R[G], Commute (z * jr) x) →
    i v ^ 2 * jr = (η v : R) • (z * jr) →
    i y ^ 2 * jr = h • jr → S (i y) * jr = -(i y * jr) →
    (i v * i y + i y * i v) * jr = 0 →
    d * jr = c₂ • ((i v - S (i v)) * jr) →
    ∃ e : R[G], e * jr = e ∧ e * e = e ∧ e * (d * jr) + (d * jr) * S e = d * jr := by
  intro i S z zi α hαC hαU hZC hZV hy₂ hYSkew hvy hd
  let δv := i v - S (i v)
  let a := i y * jr
  let u := α * a
  let D := d * jr
  have hD : D = c₂ • (δv * jr) := hd
  have hαj : α * jr = α := by change ((z - zi) * jr) * jr = _; rw [mul_assoc, hr.eq]
  have haj : a * jr = a := by change (i y * jr) * jr = _; rw [mul_assoc, hr.eq]
  have haS : S a = -a := (star_corner η jr hrC hrS _).trans hYSkew
  have hSz : S z = zi := by
    change twistedGroupAlgebraStar η
      (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)) =
        MonoidAlgebra.single (s ^ 2)⁻¹ (↑(η s) : R)
    rw [twistedGroupAlgebraStar_single, map_pow, Units.val_pow_eq_pow_val,
      pow_two (η s : R), ← mul_assoc, Units.inv_mul, one_mul]
  have hSzi : S zi = z := by
    rw [← hSz]
    exact twistedGroupAlgebraStar_involutive η z
  have hαS : S α = -α := by
    change S ((z - zi) * jr) = -((z - zi) * jr)
    rw [star_corner η jr hrC hrS, map_sub, hSz, hSzi, ← neg_mul, neg_sub]
  have huS : S u = u := by
    change twistedGroupAlgebraStar η (α * a) = _
    rw [twistedGroupAlgebraStar_mul, show twistedGroupAlgebraStar η a = -a from haS,
      show twistedGroupAlgebraStar η α = -α from hαS, neg_mul_neg, ← (hαC a).eq]
  have hDS : S D = -D := by
    rw [hD, map_smul, star_corner η jr hrC hrS]
    change c₂ • (S (i v - S (i v)) * jr) = _
    rw [map_sub, show S (S (i v)) = i v from twistedGroupAlgebraStar_involutive η _,
      ← neg_sub, neg_mul, smul_neg]
  have haAnti : a * (i v * jr) + (i v * jr) * a = 0 := by
    change (i y * jr) * (i v * jr) + (i v * jr) * (i y * jr) = 0
    rw [mul_corner jr hr hrC, mul_corner jr hr hrC, ← add_mul, add_comm]
    exact hvy
  have huAnti : u * (i v * jr) + (i v * jr) * u = 0 := by
    change (α * a) * (i v * jr) + (i v * jr) * (α * a) = 0
    rw [mul_assoc α, ← mul_assoc (i v * jr), ← (hαC (i v * jr)).eq, mul_assoc α,
      ← mul_add, haAnti, mul_zero]
  have hUD : u * D + D * u = 0 := by
    rw [hD, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    simpa only [smul_zero] using
      congrArg (c₂ • ·) (projectedSkewDifference_anticommutes η v jr u hrC hrS huS huAnti)
  have hUU (x : R[G]) : Commute (u * u) x := by
    have hAsq : a * a = h • jr := by
      change (i y * jr) * (i y * jr) = _
      rw [mul_corner jr hr hrC, ← pow_two]
      exact hy₂
    change Commute ((α * a) * (α * a)) x
    rw [← mul_assoc, mul_assoc α a α, ← (hαC a).eq, ← mul_assoc α α a, mul_assoc, hAsq]
    apply (hαC x).mul_left (hαC x) |>.mul_left
    change (h • jr) * x = x * (h • jr)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hrC x).eq]
  have hDD (x : R[G]) : Commute (D * D) x := by
    have hvC (z' : R[G]) : Commute (i v ^ 2 * jr) z' := by
      have hz' := hZC z'
      rw [hZV]
      change ((η v : R) • (z * jr)) * z' = z' * ((η v : R) • (z * jr))
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz'.eq]
    have hdC := projectedSkewDifference_square_central η v jr hr hrC hrS hvC x
    change Commute ((δv * jr) * (δv * jr)) x at hdC
    rw [hD, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    change (c₂ • (c₂ • ((δv * jr) * (δv * jr)))) * x =
      x * (c₂ • (c₂ • ((δv * jr) * (δv * jr))))
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, hdC.eq]
  have haU : IsUnit (a + (1 - jr)) := by
    have hU := isUnit_centralIdempotent_split jr hr.eq (fun x => (hrC x).eq) (i.toHomUnits y) 1
    change IsUnit (jr * i y + (1 - jr) * 1) at hU
    rwa [(hrC (i y)).eq, mul_one] at hU
  have huU : IsUnit (u + (1 - jr)) := by
    have hU := hαU.mul haU
    rwa [patch_mul jr hr hrC α a hαj haj] at hU
  have hDU : IsUnit (D + (1 - jr)) := by
    obtain ⟨d₀, hd₀⟩ := hdU
    have hU := isUnit_centralIdempotent_split jr hr.eq (fun x => (hrC x).eq) d₀ 1
    change IsUnit (jr * (d₀ : R[G]) + (1 - jr) * 1) at hU
    rwa [hd₀, (hrC d).eq, mul_one] at hU
  exact exists_twistedCupProjector_of_centerSquares_corner
    η jr u D half hh hr hrC hrS (by change (α * a) * jr = _; rw [mul_assoc, haj])
    (by change (d * jr) * jr = _; rw [mul_assoc, hr.eq]) huS hDS hUD hUU hDD huU hDU

/-- On a fixed inertia branch, the positive corner uses the central two-squares
certificate for the actual Frobenius character value. The negative corner
uses the specified square root of the negative character of v. On the remaining corner,
the central difference of the Frobenius square and its inverse supplies
the self-adjoint anticommuting element for the two-squares certificate. -/
theorem exists_twistedCupProjector_of_weightedFrobeniusCorners
    [Finite R[G]] [IsSemisimpleRing R[G]] (η : G →* Rˣ) (s v y : G)
    (r : Rˣ) (hrSq : (r : R) ^ 2 = -(η v : R))
    (j : R[G]) (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (n : ℕ) (hn : 0 < n) (w half : R) (hs : s ^ n = 1) (hw : w * (n : R) = 1)
    (hh : half + half = 1) (hZC : ∀ x : R[G],
      Commute (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R) * j) x)
    (h c₂ c₄ : R) (d : R[G]) (hdU : IsUnit d) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let z := MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)
    let E := w • ∑ l ∈ Finset.range n, z ^ l
    let δv := i v - twistedGroupAlgebraStar η (i v)
    i v ^ 2 * j = (η v : R) • (z * j) →
    i y ^ 2 * j = h • j →
    twistedGroupAlgebraStar η (i y) * j = -(i y * j) →
    (i s * i y + i y * i s) * j = 0 →
    (i v * i y + i y * i v) * j = 0 →
    d * j = c₂ • (δv * j) + (2 * c₄) • (i y * (E * j)) →
    ∃ e : R[G], e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d * j := by
  intro i z E δv hv₂ hy₂ hyS hsy hvy hd
  let S := twistedGroupAlgebraStar η
  let F : R[G] := w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l
  let jp := E * j
  let jm := (F - E) * j
  let jr := (1 - F) * j
  have hCorners := oddCup_fixedWeightedFrobeniusCorners η s j hj hC hSj n hn w hs hw hZC
  have hSsq : i s ^ 2 = (η s : R) • z := by
    change (MonoidAlgebra.single s (1 : R)) ^ 2 =
      (η s : R) • MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)
    rw [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.smul_single', Units.mul_inv]
  obtain ⟨hsum, hjData, hpm, hpr, hmr, hPz, hMz, hαC, hαU⟩ := hCorners
  have hpmem : jp ∈ [jp, jm, jr] := List.mem_cons_self
  have hmmem : jm ∈ [jp, jm, jr] := List.mem_cons_of_mem _ List.mem_cons_self
  have hrmem : jr ∈ [jp, jm, jr] := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hp, hpj, hpS, hpC⟩ := hjData jp hpmem
  obtain ⟨hm, hmj, hmS, hmC⟩ := hjData jm hmmem
  obtain ⟨hr, hrj, hrS, hrC⟩ := hjData jr hrmem
  have hTr (k a b : R[G]) (hk : k * j = k) (hab : a * j = b * j) : a * k = b * k := by
    have h := congrArg (· * k) hab
    rwa [mul_assoc, mul_assoc, (hC k).eq, hk] at h
  have hScalar (a k : R[G]) (r : R) (hk : k * j = k) (he : a * j = r • j) :
      a * k = r • k := by
    have ha := hTr k a (r • (1 : R[G])) hk (he.trans (by rw [Algebra.smul_mul_assoc, one_mul]))
    rwa [Algebra.smul_mul_assoc, one_mul] at ha
  have hYSkew (k : R[G]) (hk : k * j = k) : S (i y) * k = -(i y * k) :=
    (hTr k (S (i y)) (-(i y)) hk (hyS.trans (neg_mul _ _).symm)).trans (neg_mul _ _)
  have hZV (k : R[G]) (hk : k * j = k) :
      i v ^ 2 * k = (η v : R) • (z * k) := by
    have he := congrArg (· * k) hv₂
    rw [Algebra.smul_mul_assoc, mul_assoc, mul_assoc, (hC k).eq, hk] at he
    exact he
  have hSumD (k : R[G]) (hk : k * j = k) :
      d * k = c₂ • (δv * k) + (2 * c₄) • (i y * (jp * k)) := by
    have he := congrArg (· * k) hd
    change (d * j) * k = (c₂ • (δv * j) + (2 * c₄) • (i y * jp)) * k at he
    rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc (i y), mul_assoc d,
      mul_assoc δv, (hC k).eq, hk] at he
    exact he
  have hVplus : S (i v) * jp = i v * jp := by
    have hv : i v ^ 2 * jp = (η v : R) • jp := by rw [hZV jp hpj, hPz]
    simpa only [one_smul] using
      twistedBasisStar_mul_of_cornerSquare η v jp (η v : R) 1 hv (one_mul _)
  have hdP : d * jp = (2 * c₄) • (i y * jp) := by
    rw [hSumD jp hpj, show δv * jp = 0 by
      change (i v - S (i v)) * jp = 0; rw [sub_mul, hVplus, sub_self], hp.eq, smul_zero, zero_add]
  have hSplus : S (i s) * jp = i s * jp := by
    have hs₂ : i s ^ 2 * jp = (η s : R) • jp := by
      rw [hSsq, Algebra.smul_mul_assoc, hPz]
    simpa only [one_smul] using
      twistedBasisStar_mul_of_cornerSquare η s jp (η s : R) 1 hs₂ (one_mul _)
  have hPlusWD : (i s * jp) * (d * jp) + (d * jp) * S (i s * jp) = 0 := by
    rw [hdP, star_corner η jp hpC hpS, hSplus, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← smul_add, mul_corner jp hp hpC, mul_corner jp hp hpC, ← add_mul]
    rw [hTr jp _ 0 hpj (hsy.trans (zero_mul _).symm), zero_mul, smul_zero]
  have hPlusSq : (i s * jp) * (i s * jp) = (η s : R) • jp := by
    rw [mul_corner jp hp hpC, ← pow_two, hSsq, Algebra.smul_mul_assoc, hPz]
  have hPlusS : S (i s * jp) = i s * jp := by
    rw [star_corner η jp hpC hpS, hSplus]
  have hPlusDS : S (d * jp) = -(d * jp) := by
    rw [hdP, map_smul, star_corner η jp hpC hpS, hYSkew jp hpj, smul_neg]
  have hPlusUU (x : R[G]) : Commute ((i s * jp) * (i s * jp)) x := by
    rw [hPlusSq]
    change ((η s : R) • jp) * x = x * ((η s : R) • jp)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hpC x).eq]
  have hPlusDD (x : R[G]) : Commute ((d * jp) * (d * jp)) x := by
    have hy : (i y * jp) * (i y * jp) = h • jp := by
      rw [mul_corner jp hp hpC, ← pow_two]
      exact hScalar (i y ^ 2) jp h hpj hy₂
    rw [hdP, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hy]
    change ((2 * c₄) • ((2 * c₄) • (h • jp))) * x =
      x * ((2 * c₄) • ((2 * c₄) • (h • jp)))
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hpC x).eq]
  have hPlusU : IsUnit (i s * jp + (1 - jp)) := by
    have hU := isUnit_centralIdempotent_split jp hp.eq (fun x => (hpC x).eq)
      (i.toHomUnits s) 1
    change IsUnit (jp * i s + (1 - jp) * 1) at hU
    rwa [(hpC (i s)).eq, mul_one] at hU
  have hPlusDU : IsUnit (d * jp + (1 - jp)) := by
    obtain ⟨d₀, hd₀⟩ := hdU
    have hU := isUnit_centralIdempotent_split jp hp.eq (fun x => (hpC x).eq) d₀ 1
    change IsUnit (jp * (d₀ : R[G]) + (1 - jp) * 1) at hU
    rwa [hd₀, (hpC d).eq, mul_one] at hU
  obtain ⟨ep, hepj, hep, hepD⟩ := exists_twistedCupProjector_of_centerSquares_corner
    η jp (i s * jp) (d * jp) half hh hp hpC hpS
    (by rw [mul_assoc, hp.eq]) (by rw [mul_assoc, hp.eq]) hPlusS hPlusDS
    (by rwa [hPlusS] at hPlusWD) hPlusUU hPlusDD hPlusU hPlusDU
  have hVminus : S (i v) * jm = -(i v * jm) := by
    have hv : i v ^ 2 * jm = (-(η v : R)) • jm := by
      rw [hZV jm hmj, hMz, smul_neg, neg_smul]
    simpa only [neg_one_smul] using
      twistedBasisStar_mul_of_cornerSquare η v jm (-(η v : R)) (-1) hv
        (by rw [neg_mul_neg, one_mul])
  have hdM : d * jm = (2 * c₂) • (i v * jm) := by
    rw [hSumD jm hmj, hpm, mul_zero, smul_zero, add_zero]
    change c₂ • ((i v - S (i v)) * jm) = _
    rw [sub_mul, hVminus, sub_neg_eq_add, smul_add, two_mul, add_smul]
  have hMinusWD₀ : (i v * jm) * (d * jm) + (d * jm) * S (i v * jm) = 0 := by
    rw [hdM, star_corner η jm hmC hmS, hVminus, mul_neg,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, add_neg_cancel]
  let vm := (↑r⁻¹ : R) • (i v * jm)
  have hMinusWD : vm * (d * jm) + (d * jm) * S vm = 0 := by
    change ((↑r⁻¹ : R) • (i v * jm)) * (d * jm) +
      (d * jm) * S ((↑r⁻¹ : R) • (i v * jm)) = 0
    rw [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add,
      hMinusWD₀, smul_zero]
  have hMinusSq : vm * vm = jm := by
    change ((↑r⁻¹ : R) • (i v * jm)) * ((↑r⁻¹ : R) • (i v * jm)) = jm
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_corner jm hm hmC,
      ← pow_two, hZV jm hmj, hMz, smul_neg, ← neg_smul, ← hrSq,
      smul_smul, smul_smul]
    have hr : (↑r⁻¹ : R) * (↑r⁻¹ : R) * (r : R) ^ 2 = 1 := by
      calc
        _ = ((↑r⁻¹ : R) * (r : R)) * ((↑r⁻¹ : R) * (r : R)) := by ring
        _ = 1 := by rw [Units.inv_mul, one_mul]
    rw [hr, one_smul]
  obtain ⟨em, hemj, hem, hemD⟩ := simpleCornerCertificate η jm (d * jm) vm
    hm hmC hmS (by rw [mul_assoc, hm.eq])
    (by change ((↑r⁻¹ : R) • (i v * jm)) * jm = _
        rw [Algebra.smul_mul_assoc, mul_assoc, hm.eq]) half hh hMinusSq hMinusWD
  have hz (x : R[G]) : Commute (z * jr) x := by
    have hEq : (z * j) * jr = z * jr := by rw [mul_assoc, (hC jr).eq, hrj]
    exact hEq ▸ (hZC x).mul_left (hrC x)
  have ha : (i v * i y + i y * i v) * jr = 0 :=
    (hTr jr _ 0 hrj (hvy.trans (zero_mul _).symm)).trans (zero_mul _)
  have hD : d * jr = c₂ • (δv * jr) := by
    rw [hSumD jr hrj, hpr, mul_zero, smul_zero, add_zero]
  obtain ⟨er, herj, her, herD⟩ := remainingFrobeniusCorner η s v y jr hr hrC hrS half hh
    h c₂ d hdU hαC hαU hz (hZV jr hrj) (hScalar (i y ^ 2) jr h hrj hy₂) (hYSkew jr hrj) ha hD
  have hCross (a b k l : R[G]) (hk : ∀ x : R[G], Commute k x)
      (ha : a * k = a) (hb : b * l = b) (hkl : k * l = 0) : a * b = 0 := by
    rw [← ha, ← hb, mul_assoc a, ← mul_assoc k b l, (hk b).eq, mul_assoc b, hkl,
      mul_zero, mul_zero]
  have hpm' : ep * em = 0 := hCross ep em jp jm hpC hepj hemj hpm
  have hmp' : em * ep = 0 := hCross em ep jm jp hmC hemj hepj ((hpC jm).eq.symm.trans hpm)
  have hpr' : ep * er = 0 := hCross ep er jp jr hpC hepj herj hpr
  have hrp' : er * ep = 0 := hCross er ep jr jp hrC herj hepj ((hpC jr).eq.symm.trans hpr)
  have hmr' : em * er = 0 := hCross em er jm jr hmC hemj herj hmr
  have hrm' : er * em = 0 := hCross er em jr jm hrC herj hemj ((hmC jr).eq.symm.trans hmr)
  have hSupp (a k : R[G]) (ha : a * k = a) (hk : k * j = k) : a * j = a := by
    calc a * j = (a * k) * j := congrArg (· * j) ha.symm
         _ = a := by rw [mul_assoc, hk, ha]
  refine ⟨ep + em + er, ?_, ?_, ?_⟩
  · rw [add_mul, add_mul, hSupp ep jp hepj hpj, hSupp em jm hemj hmj, hSupp er jr herj hrj]
  · simp only [add_mul, mul_add, hep, hem, her, hpm', hmp', hpr', hrp', hmr', hrm',
      zero_add, add_zero]
  have hP := restoreCornerScore η d jp ep hpC hpS hepj hepD
  have hM := restoreCornerScore η d jm em hmC hmS hemj hemD
  have hR := restoreCornerScore η d jr er hrC hrS herj herD
  calc
    (ep + em + er) * d + d * S (ep + em + er) =
        (ep * d + d * S ep) + (em * d + d * S em) + (er * d + d * S er) := by
      simp only [map_add, add_mul, mul_add]
      abel
    _ = d * j := by rw [hP, hM, hR, ← mul_add, ← mul_add, hsum]

/-- The original character-one case uses the same weighted-corner construction. -/
theorem exists_twistedCupProjector_of_fixedFrobeniusCorners
    [Finite R[G]] [IsSemisimpleRing R[G]] (η : G →* Rˣ) (s v y : G)
    (hηs : η s = 1) (hηv : η v = -1)
    (j : R[G]) (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (n : ℕ) (hn : 0 < n) (w half : R) (hs : s ^ n = 1) (hw : w * (n : R) = 1)
    (hh : half + half = 1) (hZC : ∀ x : R[G], Commute (MonoidAlgebra.of R G (s ^ 2) * j) x)
    (h c₂ c₄ : R) (d : R[G]) (hdU : IsUnit d) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let z := i (s ^ 2)
    let E := w • ∑ l ∈ Finset.range n, z ^ l
    let δv := i v - twistedGroupAlgebraStar η (i v)
    i v ^ 2 * j = -(z * j) →
    i y ^ 2 * j = h • j →
    twistedGroupAlgebraStar η (i y) * j = -(i y * j) →
    (i s * i y + i y * i s) * j = 0 →
    (i v * i y + i y * i v) * j = 0 →
    d * j = c₂ • (δv * j) + (2 * c₄) • (i y * (E * j)) →
    ∃ e : R[G], e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d * j := by
  have hrSq : ((1 : Rˣ) : R) ^ 2 = -(η v : R) := by
    rw [Units.val_one, one_pow, hηv, Units.val_neg, Units.val_one, neg_neg]
  have hZC' : ∀ x : R[G],
      Commute (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R) * j) x := by
    simpa only [hηs, inv_one, Units.val_one, MonoidAlgebra.of_apply] using hZC
  simpa only [hηs, hηv, inv_one, Units.val_one, Units.val_neg, neg_one_smul,
    MonoidAlgebra.of_apply] using
    exists_twistedCupProjector_of_weightedFrobeniusCorners η s v y 1 hrSq j hj hC hSj
      n hn w half hs hw hh hZC' h c₂ c₄ d hdU

end JannsenWingberg
