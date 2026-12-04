/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularGroupRing
public import Nyll.JannsenWingberg.Cohomology.OddCupTameFiniteImage
public import Nyll.JannsenWingberg.Cohomology.OddCupFiniteProjector
public import Mathlib.Algebra.Notation.Pi.Basic
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryCoefficientCharacter

/-! # Nondegeneracy of the actual regular determinant trace -/

public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg.Model

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

private theorem zmodCongr_inv {m n : ℕ} (h : m = n) (x : ZMod m) :
    ZMod.ringEquivCongr h x⁻¹ = (ZMod.ringEquivCongr h x)⁻¹ := by
  subst n
  simp only [ZMod.ringEquivCongr_refl, RingEquiv.refl_apply]

variable (p : ℕ) [Fact p.Prime]
variable {Δ : Type*} [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The weighted trace computed from the actual auxiliary word has zero radical
on the regular character profiles of a finite tame quotient. -/
theorem eq_zero_of_regularTrace_pairing (hp : 2 < p) (h : ℤ_[p]ˣ) (σ τ : Δ)
    (ht : σ * τ * σ⁻¹ = τ ^ p) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ σ = 1) (hχτ : χ τ = h) (hh : h ^ (p - 1) = 1)
    (hOrder : orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom h) = p - 1)
    (a : Δ → ZMod (p ^ 1)) :
    let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
      Subgroup.zpowers (profinitePower σ π₂) : Subgroup Δ)
    let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id Δ) σ τ e
    let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    (∀ b : Δ → ZMod (p ^ 1),
      modelCharacterTrace χ₀ (fun g => a g * Y b g - b g * Y a g) = 0) → a = 0 := by
  classical
  intro e Y χ₀ hZero
  let R := ZMod (p ^ 1)
  let E := ZMod.ringEquivCongr (pow_one p)
  let F := MonoidAlgebra.mapRingEquiv Δ E
  let η : Δ →* Rˣ := invMonoidHom.comp χ₀
  let η' : Δ →* (ZMod p)ˣ := (Units.map E.toMonoidHom).comp η
  let s := profinitePower σ π₂
  let t := profinitePower τ π₂
  let U := t ^ (p + 1)
  let V := s * t ^ ((p - 1) / 2)
  let Z := t ^ ((p + 1) / 2)
  let n := e * (p - 1)
  let i := MonoidAlgebra.of R Δ
  let i' := MonoidAlgebra.of (ZMod p) Δ
  let B (g : Δ) (b : R) := (n : R)⁻¹ • ∑ j ∈ Finset.range n,
    MonoidAlgebra.single (g ^ 2) b ^ j
  let B' (g : Δ) := (n : ZMod p)⁻¹ • ∑ j ∈ Finset.range n,
    MonoidAlgebra.single (g ^ 2) (η' g : ZMod p) ^ j
  let d := i U + i V * B U (η U : R) +
    (i (s * Z) + i Z) * B V (η V : R) * B U (η U : R)
  let d' := i' U + i' V * B' U + (i' (s * Z) + i' Z) * B' V * B' U
  let C := twistedGroupAlgebraStar (1 : Δ →* Rˣ)
  let C' := twistedGroupAlgebraStar (1 : Δ →* (ZMod p)ˣ)
  let k := twistedGroupAlgebraStar η (C d) - C d
  have hOrder' : orderOf (η' τ) = p - 1 := by
    let u := Units.mapEquiv E.toMulEquiv
    change orderOf (u.toMonoidHom ((χ₀ τ)⁻¹)) = p - 1
    rw [orderOf_injective u.toMonoidHom u.injective, orderOf_inv]
    change orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom (χ τ)) = p - 1
    rw [hχτ]
    exact hOrder
  have hUnit' : IsUnit (twistedGroupAlgebraStar η' (C' d') - C' d') :=
    (oddCup_finiteTameCoefficient_units hp η' σ τ ht hOrder' 1 1 1 1).2
  have hSingle (g : Δ) (r : R) : F (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (E r) := MonoidAlgebra.mapRingEquiv_single E r g
  have hSmul (r : R) (x : R[Δ]) : F (r • x) = E r • F x := by
    ext g
    simp only [F, MonoidAlgebra.coeff_mapRingEquiv, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, map_mul]
  have hStar (θ : Δ →* Rˣ) (x : R[Δ]) :
      F (twistedGroupAlgebraStar θ x) =
        twistedGroupAlgebraStar ((Units.map E.toMonoidHom).comp θ) (F x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g r =>
      rw [twistedGroupAlgebraStar_single, hSingle, hSingle, twistedGroupAlgebraStar_single, map_mul]
      rfl
  have hOne : (Units.map E.toMonoidHom).comp (1 : Δ →* Rˣ) = 1 := by
    ext g
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
  have hB (g : Δ) : F (B g (η g : R)) = B' g := by
    change F ((n : R)⁻¹ • ∑ j ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j) =
      (n : ZMod p)⁻¹ • ∑ j ∈ Finset.range n, MonoidAlgebra.single (g ^ 2) (η' g : ZMod p) ^ j
    rw [hSmul, zmodCongr_inv, map_natCast, map_sum]
    apply congrArg ((n : ZMod p)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [map_pow, hSingle]
    rfl
  have hD : F d = d' := by
    have hI (g : Δ) : F (i g) = i' g := by
      change F (MonoidAlgebra.single g 1) = MonoidAlgebra.single g 1
      rw [hSingle, map_one]
    change F (i U + i V * B U (η U : R) +
      (i (s * Z) + i Z) * B V (η V : R) * B U (η U : R)) = d'
    simp only [map_add, map_mul, hI, hB]
    rw [← map_mul i' s Z]
  have hC : F (C d) = C' d' := by
    change F (twistedGroupAlgebraStar (1 : Δ →* Rˣ) d) = _
    rw [hStar, hOne, hD]
  have hUnit : IsUnit k := by
    have hk : F k = twistedGroupAlgebraStar η' (C' d') - C' d' := by
      change F (twistedGroupAlgebraStar η (C d) - C d) = _
      rw [map_sub, hStar η, hC]
    have hu := hUnit'.map F.symm
    rwa [← hk, F.symm_apply_apply] at hu
  let x : R[Δ] := MonoidAlgebra.coeffEquiv.symm (Finsupp.equivFunOnFinite.symm a)
  have hX (g : Δ) : x.coeff g = a g := rfl
  obtain ⟨hb₁, hb₂⟩ := wildAuxiliaryCoefficients_eq_invCharacter χ σ τ h hχσ hχτ hh
  have hProfile := (modelCharacterTrace_auxiliary_groupRing p h σ τ e χ₀ (1 : Δ)).1
  change ∀ y : R[Δ], Y (fun g => y.coeff g) = fun g =>
    (y * C (i U + i V * B U _ + (i (s * Z) + i Z) * B V _ * B U _)).coeff g at hProfile
  rw [hb₁, hb₂] at hProfile
  have hProfile' (y : R[Δ]) (g : Δ) :
      (y * C d).coeff g = Y (fun u => y.coeff u) g := (congrFun (hProfile y) g).symm
  have hx : x = 0 := by
    apply eq_zero_of_twistedGroupAlgebra_pairing η k x hUnit
    intro y
    have he := weightedDeterminant_eq_twistedCoefficient η d x y
    change (x * k * twistedGroupAlgebraStar η y).coeff 1 =
      ∑ g : Δ, (η g : R) * (x.coeff g * (y * C d).coeff g - y.coeff g * (x * C d).coeff g) at he
    rw [he]
    simp only [hProfile', hX]
    exact hZero (fun g => y.coeff g)
  funext g
  rw [← hX, hx]
  rfl

section TamePreimage

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

local instance instMarkedNondegenerateTopologicalGroup
    {H T : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    (π : H →ₜ* T) (J : OpenNormalSubgroup T) :
    IsTopologicalGroup (markedPreimage π J) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage π J : Subgroup H)))

/-- Every nonzero marked regular profile on a model tame preimage has a regular
partner whose actual cup class is nonzero. -/
theorem exists_nonzero_regularCup_of_profile (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    [Finite (TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p)))]
    (s : TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p)) →
      TamePresentation.Carrier p) (hs : Function.RightInverse s (quotientProj J))
    (χ : TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p)) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (hOrder : orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom h) = p - 1)
    (a : (TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p))) →
      ZMod (p ^ 1)) (ha : a ≠ 0) :
    let T := TamePresentation.Carrier p
    let D := T ⧸ (J : Subgroup T)
    let q := quotientProj J
    let f := fromRelativeFree p h
    let π := tameProjection p h
    let U := markedPreimage (π.comp f) J
    let X := markedPreimage π J
    let j : U →ₜ* X := markedRestriction (πE := π.comp f) (πG := π) f rfl J
    let E := ZMod.ringEquivCongr (pow_one p)
    ∃ (b : D → ZMod (p ^ 1)) (α β : ContinuousH1ZMod (p := p) (G := X)),
      (∀ (t : T) (u : U),
        ((u : RelativeFree p) = relativeTameSection p t ∨ (u : RelativeFree p) =
          relativeTameSection p t * relativeGenerator p .wildZero * (relativeTameSection p t)⁻¹) →
        α (Additive.ofMul (j u)) = 0 ∧ β (Additive.ofMul (j u)) = 0) ∧
      (∀ (t : T) (u : U), (u : RelativeFree p) =
        relativeTameSection p t * relativeGenerator p .wildOne * (relativeTameSection p t)⁻¹ →
        α (Additive.ofMul (j u)) = E (a (q t)) ∧ β (Additive.ofMul (j u)) = E (b (q t))) ∧
      continuousH1CupClassLifted α β ≠ 0 := by
  classical
  intro T D q f π U X j E
  let : Fintype D := Fintype.ofFinite D
  let : DiscreteTopology D := inferInstance
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  have hTame : σ * τ * σ⁻¹ = τ ^ p := by
    change q (TamePresentation.sigma p) * q (TamePresentation.tau p) *
      (q (TamePresentation.sigma p))⁻¹ = q (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
    Subgroup.zpowers (profinitePower σ π₂) : Subgroup D)
  let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id D) σ τ e
  let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
  have hPartner : ∃ b : D → ZMod (p ^ 1),
      modelCharacterTrace χ₀ (fun g => a g * Y b g - b g * Y a g) ≠ 0 := by
    by_contra hNoPartner
    apply ha
    apply eq_zero_of_regularTrace_pairing p hp _ σ τ hTame χ hχσ hχτ hh hOrder a
    intro b
    by_contra hb
    exact hNoPartner ⟨b, hb⟩
  obtain ⟨b, hb⟩ := hPartner
  obtain ⟨tr, _, hTrace⟩ := exists_modelRegularCupTrace_on_tamePreimage p hp h J s hs χ
    hχσ hχτ hh
  obtain ⟨α, β, hZeros, hProfiles, hTr⟩ := hTrace a b
  refine ⟨b, α, β, hZeros, hProfiles, ?_⟩
  intro hz
  apply hb
  apply E.injective
  rw [← hTr, hz, map_zero, map_zero]

end TamePreimage

end JannsenWingberg.Model


namespace JannsenWingberg

private theorem eq_zero_of_regularBlocks_pairing
    {R G : Type*} [CommRing R] [Group G] (η : G →* Rˣ) (n : ℕ) (d : R[G])
    (hd : n % 2 ≠ 0 → IsUnit d) (A : Fin n → R[G]) :
    let pad (B : Fin n → R[G]) (i : ℕ) := if hi : i < n then B ⟨i, hi⟩ else 0
    let C (B : Fin n → R[G]) :=
      (if n % 2 = 0 then 0 else
        (pad A 0 * d * twistedGroupAlgebraStar η (pad B 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad A (n % 2 + 2 * j) * twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j + 1)) -
          pad A (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j))).coeff 1
    (∀ B, C B = 0) → A = 0 := by
  classical
  intro pad C hZero
  let ε := n % 2
  have hε : ε < 2 := Nat.mod_lt n (by decide)
  have hn : ε + 2 * (n / 2) = n := Nat.mod_add_div n 2
  have hPad (i : Fin n) : pad A i.val = A i := by
    change (if hi : i.val < n then A ⟨i.val, hi⟩ else 0) = A i
    rw [dite_eq_left i.isLt]
  have hSingle (i : Fin n) (y : R[G]) (k : ℕ) :
      pad (Pi.single i y) k = if k = i.val then y else 0 := by
    change (if hk : k < n then (Pi.single i y : Fin n → R[G]) ⟨k, hk⟩ else 0) = _
    by_cases hk : k < n
    · rw [dite_eq_left hk, Pi.single_apply]
      simp only [Fin.ext_iff]
    · have hki : k ≠ i.val := by
        intro heq
        exact hk (heq.symm ▸ i.isLt)
      rw [dite_eq_right hk, ite_eq_right hki]
  have hHeadZero (i : Fin n) (hi : ε ≤ i.val) (y : R[G]) :
      (if n % 2 = 0 then 0 else
        (pad A 0 * d * twistedGroupAlgebraStar η (pad (Pi.single i y) 0)).coeff 1) = 0 := by
    by_cases he : n % 2 = 0
    · exact ite_eq_left he
    · have hi₀ : 0 ≠ i.val := by
        change ε ≠ 0 at he
        omega
      rw [ite_eq_right he, hSingle, ite_eq_right hi₀, map_zero, mul_zero,
        MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hRight (j : ℕ) (hj : j < n / 2) (y : R[G]) :
      C (Pi.single (⟨ε + 2 * j + 1, by omega⟩ : Fin n) y) =
        (pad A (ε + 2 * j) * twistedGroupAlgebraStar η y).coeff 1 := by
    let i : Fin n := ⟨ε + 2 * j + 1, by omega⟩
    change (if n % 2 = 0 then 0 else
      (pad A 0 * d * twistedGroupAlgebraStar η (pad (Pi.single i y) 0)).coeff 1) +
      ∑ k ∈ Finset.range (n / 2),
        (pad A (ε + 2 * k) * twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k + 1)) -
          pad A (ε + 2 * k + 1) *
            twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k))).coeff 1 = _
    rw [hHeadZero i (by change ε ≤ ε + 2 * j + 1; omega), zero_add]
    rw [Finset.sum_eq_single j]
    · have hne : ε + 2 * j ≠ i.val := by change ε + 2 * j ≠ ε + 2 * j + 1; omega
      rw [hSingle, ite_eq_left rfl, hSingle, ite_eq_right hne, map_zero, mul_zero,
        sub_zero]
    · intro k _ hkj
      have hne₁ : ε + 2 * k + 1 ≠ i.val := by
        change ε + 2 * k + 1 ≠ ε + 2 * j + 1
        omega
      have hne₀ : ε + 2 * k ≠ i.val := by
        change ε + 2 * k ≠ ε + 2 * j + 1
        omega
      rw [hSingle, ite_eq_right hne₁, hSingle, ite_eq_right hne₀]
      simp only [map_zero, mul_zero, sub_self, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hj)).elim
  have hLeft (j : ℕ) (hj : j < n / 2) (y : R[G]) :
      C (Pi.single (⟨ε + 2 * j, by omega⟩ : Fin n) y) =
        -(pad A (ε + 2 * j + 1) * twistedGroupAlgebraStar η y).coeff 1 := by
    let i : Fin n := ⟨ε + 2 * j, by omega⟩
    change (if n % 2 = 0 then 0 else
      (pad A 0 * d * twistedGroupAlgebraStar η (pad (Pi.single i y) 0)).coeff 1) +
      ∑ k ∈ Finset.range (n / 2),
        (pad A (ε + 2 * k) * twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k + 1)) -
          pad A (ε + 2 * k + 1) *
            twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k))).coeff 1 = _
    rw [hHeadZero i (by change ε ≤ ε + 2 * j; omega), zero_add]
    rw [Finset.sum_eq_single j]
    · have hne : ε + 2 * j + 1 ≠ i.val := by change ε + 2 * j + 1 ≠ ε + 2 * j; omega
      rw [hSingle, ite_eq_right hne, hSingle, ite_eq_left rfl, map_zero, mul_zero,
        zero_sub, MonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    · intro k _ hkj
      have hne₁ : ε + 2 * k + 1 ≠ i.val := by
        change ε + 2 * k + 1 ≠ ε + 2 * j
        omega
      have hne₀ : ε + 2 * k ≠ i.val := by
        change ε + 2 * k ≠ ε + 2 * j
        omega
      rw [hSingle, ite_eq_right hne₁, hSingle, ite_eq_right hne₀]
      simp only [map_zero, mul_zero, sub_self, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hj)).elim
  have hPairs (j : ℕ) (hj : j < n / 2) :
      pad A (ε + 2 * j) = 0 ∧ pad A (ε + 2 * j + 1) = 0 := by
    constructor
    · apply eq_zero_of_twistedGroupAlgebra_pairing η 1 _ isUnit_one
      intro y
      rw [mul_one, ← hRight j hj y]
      exact hZero _
    · apply eq_zero_of_twistedGroupAlgebra_pairing η 1 _ isUnit_one
      intro y
      rw [mul_one]
      apply neg_eq_zero.mp
      rw [← hLeft j hj y]
      exact hZero _
  have hHead (he : n % 2 ≠ 0) : pad A 0 = 0 := by
    apply eq_zero_of_twistedGroupAlgebra_pairing η d _ (hd he)
    intro y
    let i : Fin n := ⟨0, by change ε ≠ 0 at he; omega⟩
    have hz := hZero (Pi.single i y)
    change (if n % 2 = 0 then 0 else
      (pad A 0 * d * twistedGroupAlgebraStar η (pad (Pi.single i y) 0)).coeff 1) +
      ∑ k ∈ Finset.range (n / 2),
        (pad A (ε + 2 * k) * twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k + 1)) -
          pad A (ε + 2 * k + 1) *
            twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k))).coeff 1 = 0 at hz
    rw [ite_eq_right he, hSingle, ite_eq_left rfl] at hz
    have hsum : (∑ k ∈ Finset.range (n / 2),
        (pad A (ε + 2 * k) * twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k + 1)) -
          pad A (ε + 2 * k + 1) *
            twistedGroupAlgebraStar η (pad (Pi.single i y) (ε + 2 * k))).coeff 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne₁ : ε + 2 * k + 1 ≠ i.val := by change ε + 2 * k + 1 ≠ 0; omega
      have hne₀ : ε + 2 * k ≠ i.val := by
        change ε + 2 * k ≠ 0
        change ε ≠ 0 at he
        omega
      rw [hSingle, ite_eq_right hne₁, hSingle, ite_eq_right hne₀]
      simp only [map_zero, mul_zero, sub_self, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [hsum, add_zero] at hz
    exact hz
  funext i
  have hiBound := i.isLt
  change A i = 0
  rw [← hPad i]
  by_cases hi : i.val < ε
  · have he : n % 2 ≠ 0 := by change ε ≠ 0; omega
    have hi₀ : i.val = 0 := by omega
    rw [hi₀]
    exact hHead he
  · let j := (i.val - ε) / 2
    have hj : j < n / 2 := by dsimp only [j]; omega
    have hCases : i.val = ε + 2 * j ∨ i.val = ε + 2 * j + 1 := by
      dsimp only [j]
      omega
    rcases hCases with h | h
    · rw [h]
      exact (hPairs j hj).1
    · rw [h]
      exact (hPairs j hj).2

namespace FiniteExtensionModel

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The residual form of all regular coordinates has zero radical. Its even
pairs are extracted separately by the original single-coordinate profiles;
its odd first coordinate uses the unit supplied by the full tame calculation
with the original integer square-class choices. -/
theorem eq_zero_of_residual_regularBlocks_pairing
    {p : ℕ} [Fact p.Prime] {Δ : Type*} [Group Δ] [Finite Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ]
    (hp : 2 < p) (n f : ℕ) (η : Δ →* (ZMod p)ˣ) (σ τ : Δ) (a b : ℤ)
    (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f))
    (hOdd : n % 2 ≠ 0 → Odd f ∧ η τ ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(η (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p))) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let U := t ^ (p + 1)
    let V := s * t ^ a
    let W := s * t ^ b
    let Z := t ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup Δ) * (p - 1)
    let i := MonoidAlgebra.of R Δ
    let P (g : Δ) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let c := i U + i V * P U + (i W + i Z) * P V * P U
    let q₀ := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c
    let D := twistedGroupAlgebraStar η q₀ - q₀
    let pad (A : Fin n → R[Δ]) (j : ℕ) := if hj : j < n then A ⟨j, hj⟩ else 0
    ∀ A : Fin n → R[Δ],
      (∀ B : Fin n → R[Δ],
        (if n % 2 = 0 then 0 else
          (pad A 0 * D * twistedGroupAlgebraStar η (pad B 0)).coeff 1) +
        ∑ j ∈ Finset.range (n / 2),
          (pad A (n % 2 + 2 * j) *
              twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j + 1)) -
            pad A (n % 2 + 2 * j + 1) *
              twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j))).coeff 1 = 0) → A = 0 := by
  intro R s t U V W Z N i P c q₀ D pad A hZero
  have hUnit (hn : n % 2 ≠ 0) : IsUnit D := by
    obtain ⟨hf, hSign, hSquare, hnonSquare⟩ := hOdd hn
    exact (exists_oddCup_integer_kernelProjector_finiteTame hp η σ τ f hf hTame
      hSign a b hSquare hnonSquare).1
  exact eq_zero_of_regularBlocks_pairing η n D hUnit A hZero

/-- The same complete regular block form is nondegenerate over the original
prime-power coefficient ring. The only odd-block input is the residual square
data of the original tame elements, which supplies the actual integral unit. -/
theorem eq_zero_of_integral_regularBlocks_pairing
    {p : ℕ} [Fact p.Prime] {Δ : Type*} [Group Δ] [Finite Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ]
    (hp : 2 < p) (depth : ℕ) (hDepth : 0 < depth) (n f : ℕ)
    (η : Δ →* (ZMod (p ^ depth))ˣ) (σ τ : Δ) (a b : ℤ)
    (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f)) :
    let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
    let η₀ := (Units.map red.toMonoidHom).comp η
    (n % 2 ≠ 0 → Odd f ∧ η₀ τ ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(η₀ (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η₀ (σ * τ ^ b) : ZMod p))) →
    let R := ZMod (p ^ depth)
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let U := t ^ (p + 1)
    let V := s * t ^ a
    let W := s * t ^ b
    let Z := t ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup Δ) * (p - 1)
    let i := MonoidAlgebra.of R Δ
    let P (g : Δ) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let c := i U + i V * P U + (i W + i Z) * P V * P U
    let q₀ := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c
    let D := twistedGroupAlgebraStar η q₀ - q₀
    let pad (A : Fin n → R[Δ]) (j : ℕ) := if hj : j < n then A ⟨j, hj⟩ else 0
    ∀ A : Fin n → R[Δ],
      (∀ B : Fin n → R[Δ],
        (if n % 2 = 0 then 0 else
          (pad A 0 * D * twistedGroupAlgebraStar η (pad B 0)).coeff 1) +
        ∑ j ∈ Finset.range (n / 2),
          (pad A (n % 2 + 2 * j) *
              twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j + 1)) -
            pad A (n % 2 + 2 * j + 1) *
              twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j))).coeff 1 = 0) → A = 0 := by
  intro red η₀ hOdd R s t U V W Z N i P c q₀ D pad A hZero
  have hUnit (hn : n % 2 ≠ 0) : IsUnit D := by
    obtain ⟨hf, hSign, hSquare, hnonSquare⟩ := hOdd hn
    exact oddCup_integral_integer_skewKernel_isUnit hp depth hDepth η σ τ f hf hTame
      a b hSign hSquare hnonSquare
  exact eq_zero_of_regularBlocks_pairing η n D hUnit A hZero

end FiniteExtensionModel

end JannsenWingberg
