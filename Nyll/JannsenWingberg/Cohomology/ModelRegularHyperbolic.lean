/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Nyll.JannsenWingberg.Cohomology.ModelRegularGroupRing
public import Nyll.JannsenWingberg.Cohomology.OddCupFiniteProjector
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryCoefficientCharacter

/-! # An equivariant pair of isotropic summands for the model regular cup -/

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

/-- The actual regular trace admits an idempotent commuting with every left
translation. Its image and complementary image are isotropic for the trace
form, giving the equivariant hyperbolic decomposition. -/
theorem exists_regularTrace_hyperbolicProjector (hp : 2 < p) (h : ℤ_[p]ˣ) (σ τ : Δ)
    (ht : σ * τ * σ⁻¹ = τ ^ p) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ σ = 1) (hχτ : χ τ = h) (hh : h ^ (p - 1) = 1)
    (hOrder : orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom h) = p - 1) :
    let R := ZMod (p ^ 1)
    let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
      Subgroup.zpowers (profinitePower σ π₂) : Subgroup Δ)
    let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id Δ) σ τ e
    let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    let b (x y : Δ → R) := modelCharacterTrace χ₀ (fun g => x g * Y y g - y g * Y x g)
    ∃ P : (Δ → R) →ₗ[R] (Δ → R), P.comp P = P ∧
      (∀ (g : Δ) (x : Δ → R), P (fun z => x (g * z)) = fun z => P x (g * z)) ∧
      (∀ x y, b (P x) (P y) = 0) ∧ ∀ x y, b (x - P x) (y - P y) = 0 := by
  classical
  intro R e Y χ₀ b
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
  let B (g : Δ) (c : R) := (n : R)⁻¹ • ∑ j ∈ Finset.range n,
    MonoidAlgebra.single (g ^ 2) c ^ j
  let B' (g : Δ) := (n : ZMod p)⁻¹ • ∑ j ∈ Finset.range n,
    MonoidAlgebra.single (g ^ 2) (η' g : ZMod p) ^ j
  let D := i U + i V * B U (η U : R) +
    (i (s * Z) + i Z) * B V (η V : R) * B U (η U : R)
  let D' := i' U + i' V * B' U + (i' (s * Z) + i' Z) * B' V * B' U
  let C := twistedGroupAlgebraStar (1 : Δ →* Rˣ)
  let C' := twistedGroupAlgebraStar (1 : Δ →* (ZMod p)ˣ)
  let S := twistedGroupAlgebraStar η
  let d := S (C D) - C D
  let d' := twistedGroupAlgebraStar η' (C' D') - C' D'
  have hOrder' : orderOf (η' τ) = p - 1 := by
    let u := Units.mapEquiv E.toMulEquiv
    change orderOf (u.toMonoidHom ((χ₀ τ)⁻¹)) = p - 1
    rw [orderOf_injective u.toMonoidHom u.injective, orderOf_inv]
    change orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom (χ τ)) = p - 1
    rw [hχτ]
    exact hOrder
  have hησ : η' σ = 1 := by
    have hχ : χ₀ σ = 1 := by
      change Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom (χ σ) = 1
      rw [hχσ, map_one]
    change Units.map E.toMonoidHom ((χ₀ σ)⁻¹) = 1
    rw [hχ, inv_one, map_one]
  obtain ⟨j', hIdem', hCert'⟩ :=
    exists_oddCup_kernelProjector_finiteTame hp η' σ τ ht hOrder' hησ
  change j' * d' + d' * twistedGroupAlgebraStar η' j' = d' at hCert'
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
  have hD : F D = D' := by
    have hI (g : Δ) : F (i g) = i' g := by
      change F (MonoidAlgebra.single g 1) = MonoidAlgebra.single g 1
      rw [hSingle, map_one]
    change F (i U + i V * B U (η U : R) +
      (i (s * Z) + i Z) * B V (η V : R) * B U (η U : R)) = D'
    simp only [map_add, map_mul, hI, hB]
    rw [← map_mul i' s Z]
  have hC : F (C D) = C' D' := by
    change F (twistedGroupAlgebraStar (1 : Δ →* Rˣ) D) = _
    rw [hStar, hOne, hD]
  have hd : F d = d' := by
    change F (twistedGroupAlgebraStar η (C D) - C D) = _
    rw [map_sub, hStar η, hC]
  let j := F.symm j'
  have hJ : F j = j' := F.apply_symm_apply _
  have he : j * j = j := F.injective (by rw [map_mul, hJ, hIdem'])
  have hProj : j * d + d * S j = d := by
    apply F.injective
    change F (j * d + d * twistedGroupAlgebraStar η j) = F d
    rw [map_add, map_mul, map_mul, hStar η, hJ, hd]
    exact hCert'
  have hS₁ : S 1 = 1 := by
    change twistedGroupAlgebraStar η 1 = 1
    rw [MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one, map_one,
      Units.val_one, mul_one]
  have hSqS : S j * S j = S j := by
    have hh := congrArg S he
    change twistedGroupAlgebraStar η (j * j) = S j at hh
    rwa [twistedGroupAlgebraStar_mul] at hh
  have hIso : j * d * S j = 0 := by
    have hh := congrArg (· * S j) hProj
    rw [add_mul, mul_assoc d, hSqS] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have hIso' : (1 - j) * d * S (1 - j) = 0 := by
    rw [map_sub, hS₁, mul_sub, mul_one, sub_mul, one_mul, sub_mul, hIso, sub_zero,
      ← sub_add_eq_sub_sub, hProj, sub_self]
  let L : R[Δ] ≃ₗ[R] (Δ → R) :=
    (MonoidAlgebra.coeffLinearEquiv (R := R) (S := R) (M := Δ)).trans
      (Finsupp.linearEquivFunOnFinite R R Δ)
  have hL (x : R[Δ]) (g : Δ) : L x g = x.coeff g := rfl
  let P := L.toLinearMap.comp ((LinearMap.mulRight R j).comp L.symm.toLinearMap)
  have hP (x : Δ → R) : L.symm (P x) = L.symm x * j := L.symm_apply_apply _
  obtain ⟨hb₁, hb₂⟩ := wildAuxiliaryCoefficients_eq_invCharacter χ σ τ h hχσ hχτ hh
  have hProfile := (modelCharacterTrace_auxiliary_groupRing p h σ τ e χ₀ (1 : Δ)).1
  change ∀ y : R[Δ], Y (fun g => y.coeff g) = fun g =>
    (y * C (i U + i V * B U _ + (i (s * Z) + i Z) * B V _ * B U _)).coeff g at hProfile
  rw [hb₁, hb₂] at hProfile
  have hY (x : R[Δ]) (g : Δ) : (x * C D).coeff g = Y (L x) g :=
    (congrFun (hProfile x) g).symm
  have hTrace (x y : Δ → R) : b x y = (L.symm x * d * S (L.symm y)).coeff 1 := by
    have hT := weightedDeterminant_eq_twistedCoefficient η D (L.symm x) (L.symm y)
    change (L.symm x * d * S (L.symm y)).coeff 1 =
      ∑ g : Δ, (η g : R) * ((L.symm x).coeff g * (L.symm y * C D).coeff g -
        (L.symm y).coeff g * (L.symm x * C D).coeff g) at hT
    simp only [hY, L.apply_symm_apply, ← hL] at hT
    exact hT.symm
  have hLeft (g : Δ) (x : Δ → R) :
      L.symm (fun z => x (g * z)) = i g⁻¹ * L.symm x := by
    apply L.injective
    funext z
    rw [L.apply_symm_apply, hL]
    change x (g * z) = (MonoidAlgebra.single g⁻¹ 1 * L.symm x).coeff z
    rw [MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul, ← hL, L.apply_symm_apply]
  have hComplement (x : Δ → R) : L.symm (x - P x) = L.symm x * (1 - j) := by
    rw [map_sub, hP, mul_sub, mul_one]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply L.symm.injective
    change L.symm (P (P x)) = L.symm (P x)
    rw [hP, hP, mul_assoc, he]
  · intro g x
    apply L.symm.injective
    rw [hP, hLeft, hLeft, hP, mul_assoc]
  · intro x y
    rw [hTrace, hP, hP]
    change (L.symm x * j * d * twistedGroupAlgebraStar η (L.symm y * j)).coeff 1 = 0
    rw [twistedGroupAlgebraStar_mul]
    have hz : L.symm x * j * d * (S j * S (L.symm y)) = 0 := by
      calc
        _ = L.symm x * (j * d * S j) * S (L.symm y) := by simp only [mul_assoc]
        _ = _ := by rw [hIso, mul_zero, zero_mul]
    rw [hz]
    rfl
  · intro x y
    rw [hTrace, hComplement, hComplement]
    change (L.symm x * (1 - j) * d *
      twistedGroupAlgebraStar η (L.symm y * (1 - j))).coeff 1 = 0
    rw [twistedGroupAlgebraStar_mul]
    have hz : L.symm x * (1 - j) * d * (S (1 - j) * S (L.symm y)) = 0 := by
      calc
        _ = L.symm x * ((1 - j) * d * S (1 - j)) * S (L.symm y) := by simp only [mul_assoc]
        _ = _ := by rw [hIso', mul_zero, zero_mul]
    rw [hz]
    rfl

end JannsenWingberg.Model


namespace JannsenWingberg

private theorem exists_regularBlocks_projector_of_kernelProjector
    {R G : Type*} [CommRing R] [Group G] (η : G →* Rˣ)
    (n : ℕ) (d e : R[G]) (he : e * e = e)
    (hCert : n % 2 ≠ 0 → e * d + d * twistedGroupAlgebraStar η e = d) :
    let pad (A : Fin n → R[G]) (j : ℕ) := if hj : j < n then A ⟨j, hj⟩ else 0
    let pair (A B : Fin n → R[G]) :=
      (if n % 2 = 0 then 0 else
        (pad A 0 * d * twistedGroupAlgebraStar η (pad B 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad A (n % 2 + 2 * j) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j + 1)) -
          pad A (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j))).coeff 1
    ∃ P : (Fin n → R[G]) →ₗ[R] (Fin n → R[G]), P.comp P = P ∧
      (∀ (z : R[G]) (A : Fin n → R[G]),
        P (fun k => z * A k) = fun k => z * P A k) ∧
      (∀ A B, pair (P A) (P B) = 0) ∧
      ∀ A B, pair (A - P A) (B - P B) = 0 := by
  classical
  intro pad pair
  let S := twistedGroupAlgebraStar η
  let P : (Fin n → R[G]) →ₗ[R] (Fin n → R[G]) :=
    { toFun := fun A k =>
        if n % 2 = 0 then (if k.val % 2 = 0 then A k else 0) else
        if k.val = 0 then A k * e else (if k.val % 2 = 1 then A k else 0)
      map_add' := fun A B => by
        funext k
        simp only [Pi.add_apply]
        split_ifs <;> simp only [add_mul, add_zero]
      map_smul' := fun r A => by
        funext k
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp only [smul_mul_assoc, smul_zero] }
  have hP (A : Fin n → R[G]) (k : Fin n) : P A k =
      if n % 2 = 0 then (if k.val % 2 = 0 then A k else 0) else
      if k.val = 0 then A k * e else (if k.val % 2 = 1 then A k else 0) := rfl
  have hPadP (A : Fin n → R[G]) (k : ℕ) (hk : k < n) : pad (P A) k =
      if n % 2 = 0 then (if k % 2 = 0 then pad A k else 0) else
      if k = 0 then pad A k * e else (if k % 2 = 1 then pad A k else 0) := by
    simp only [pad, dite_eq_left hk, hP]
  have hPadSub (A B : Fin n → R[G]) (k : ℕ) :
      pad (A - B) k = pad A k - pad B k := by
    by_cases hk : k < n
    · simp only [pad, dite_eq_left hk, Pi.sub_apply]
    · simp only [pad, dite_eq_right hk, sub_self]
  have hBlock (A : Fin n → R[G]) (j : ℕ) (hj : j < n / 2) :
      pad (P A) (n % 2 + 2 * j) = pad A (n % 2 + 2 * j) ∧
      pad (P A) (n % 2 + 2 * j + 1) = 0 := by
    have hε : n % 2 < 2 := Nat.mod_lt n (by decide)
    have hn : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
    have hlo : n % 2 + 2 * j < n := by omega
    have hhi : n % 2 + 2 * j + 1 < n := by omega
    rw [hPadP A _ hlo, hPadP A _ hhi]
    by_cases hEven : n % 2 = 0
    · have hFirst : (n % 2 + 2 * j) % 2 = 0 := by omega
      have hSecond : (n % 2 + 2 * j + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left hEven, ite_eq_left hEven, ite_eq_left hFirst, ite_eq_right hSecond]
      exact ⟨rfl, rfl⟩
    · have hFirstZero : n % 2 + 2 * j ≠ 0 := by omega
      have hSecondZero : n % 2 + 2 * j + 1 ≠ 0 := by omega
      have hFirst : (n % 2 + 2 * j) % 2 = 1 := by omega
      have hSecond : (n % 2 + 2 * j + 1) % 2 ≠ 1 := by omega
      rw [ite_eq_right hEven, ite_eq_right hEven, ite_eq_right hFirstZero, ite_eq_right hSecondZero,
        ite_eq_left hFirst, ite_eq_right hSecond]
      exact ⟨rfl, rfl⟩
  have hHead (A : Fin n → R[G]) (hOdd : n % 2 ≠ 0) :
      pad (P A) 0 = pad A 0 * e := by
    have hn : 0 < n := by omega
    rw [hPadP A 0 hn, ite_eq_right hOdd, ite_eq_left rfl]
  have hStarOne : S 1 = 1 := by
    change twistedGroupAlgebraStar η 1 = 1
    rw [MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one, map_one,
      Units.val_one, mul_one]
  have hStarIdem : S e * S e = S e := by
    have h := congrArg S he
    change twistedGroupAlgebraStar η (e * e) = S e at h
    rwa [twistedGroupAlgebraStar_mul] at h
  have hIso (hOdd : n % 2 ≠ 0) : e * d * S e = 0 := by
    have h := congrArg (· * S e) (hCert hOdd)
    rw [add_mul, mul_assoc d, hStarIdem] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  have hIsoCompl (hOdd : n % 2 ≠ 0) : (1 - e) * d * S (1 - e) = 0 := by
    rw [map_sub, hStarOne, mul_sub, mul_one, sub_mul, one_mul, sub_mul,
      hIso hOdd, sub_zero, ← sub_add_eq_sub_sub, hCert hOdd, sub_self]
  have hHeadIso (A B : Fin n → R[G]) :
      (if n % 2 = 0 then 0 else
        (pad (P A) 0 * d * S (pad (P B) 0)).coeff 1) = 0 := by
    by_cases hEven : n % 2 = 0
    · exact ite_eq_left hEven
    · rw [ite_eq_right hEven, hHead A hEven, hHead B hEven]
      change ((pad A 0 * e) * d * twistedGroupAlgebraStar η (pad B 0 * e)).coeff 1 = 0
      rw [twistedGroupAlgebraStar_mul]
      have h : (pad A 0 * e) * d * (S e * S (pad B 0)) = 0 := by
        calc
          _ = pad A 0 * (e * d * S e) * S (pad B 0) := by simp only [mul_assoc]
          _ = 0 := by rw [hIso hEven, mul_zero, zero_mul]
      rw [h]
      rfl
  have hHeadCompl (A B : Fin n → R[G]) :
      (if n % 2 = 0 then 0 else
        (pad (A - P A) 0 * d * S (pad (B - P B) 0)).coeff 1) = 0 := by
    by_cases hEven : n % 2 = 0
    · exact ite_eq_left hEven
    · have hSub (C : Fin n → R[G]) : pad (C - P C) 0 = pad C 0 * (1 - e) := by
        rw [hPadSub, hHead C hEven, mul_sub, mul_one]
      rw [ite_eq_right hEven, hSub A, hSub B]
      change ((pad A 0 * (1 - e)) * d *
        twistedGroupAlgebraStar η (pad B 0 * (1 - e))).coeff 1 = 0
      rw [twistedGroupAlgebraStar_mul]
      have h : (pad A 0 * (1 - e)) * d * (S (1 - e) * S (pad B 0)) = 0 := by
        calc
          _ = pad A 0 * ((1 - e) * d * S (1 - e)) * S (pad B 0) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hIsoCompl hEven, mul_zero, zero_mul]
      rw [h]
      rfl
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro A
    funext k
    change P (P A) k = P A k
    simp only [hP]
    split_ifs <;> simp only [mul_assoc, he]
  · intro z A
    funext k
    simp only [hP]
    split_ifs <;> simp only [mul_assoc, mul_zero]
  · intro A B
    change (if n % 2 = 0 then 0 else
      (pad (P A) 0 * d * S (pad (P B) 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad (P A) (n % 2 + 2 * j) * S (pad (P B) (n % 2 + 2 * j + 1)) -
          pad (P A) (n % 2 + 2 * j + 1) * S (pad (P B) (n % 2 + 2 * j))).coeff 1 = 0
    rw [hHeadIso, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    rw [(hBlock A j (Finset.mem_range.mp hj)).2,
      (hBlock B j (Finset.mem_range.mp hj)).2]
    simp only [map_zero, mul_zero, zero_mul, sub_self,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro A B
    change (if n % 2 = 0 then 0 else
      (pad (A - P A) 0 * d * S (pad (B - P B) 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad (A - P A) (n % 2 + 2 * j) * S (pad (B - P B) (n % 2 + 2 * j + 1)) -
          pad (A - P A) (n % 2 + 2 * j + 1) * S (pad (B - P B) (n % 2 + 2 * j))).coeff 1 = 0
    rw [hHeadCompl, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hPadSub, (hBlock A j (Finset.mem_range.mp hj)).1, sub_self,
      hPadSub B (P B) (n % 2 + 2 * j),
      (hBlock B j (Finset.mem_range.mp hj)).1, sub_self]
    simp only [map_zero, mul_zero, zero_mul, sub_self,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

namespace FiniteExtensionModel

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The full residual regular block form has a projector commuting with every
left group-ring multiplication. It uses the original integer-parameter odd
projector on its first coordinate and the original ordered even pairs on all
remaining coordinates; both resulting summands are isotropic. -/
theorem exists_residual_regularBlocks_hyperbolicProjector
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
    let pair (A B : Fin n → R[Δ]) :=
      (if n % 2 = 0 then 0 else
        (pad A 0 * D * twistedGroupAlgebraStar η (pad B 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad A (n % 2 + 2 * j) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j + 1)) -
          pad A (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j))).coeff 1
    ∃ Q : (Fin n → R[Δ]) →ₗ[R] (Fin n → R[Δ]), Q.comp Q = Q ∧
      (∀ (z : R[Δ]) (A : Fin n → R[Δ]),
        Q (fun k => z * A k) = fun k => z * Q A k) ∧
      (∀ A B, pair (Q A) (Q B) = 0) ∧
      ∀ A B, pair (A - Q A) (B - Q B) = 0 := by
  intro R s t U V W Z N i P c q₀ D pad pair
  obtain ⟨e, he, hCert⟩ : ∃ e : R[Δ], e * e = e ∧
      (n % 2 ≠ 0 → e * D + D * twistedGroupAlgebraStar η e = D) := by
    by_cases hEven : n % 2 = 0
    · exact ⟨0, mul_zero 0, fun hOdd => (hOdd hEven).elim⟩
    · obtain ⟨hf, hSign, hSquare, hnonSquare⟩ := hOdd hEven
      obtain ⟨e, he, hCert⟩ := (exists_oddCup_integer_kernelProjector_finiteTame
        hp η σ τ f hf hTame hSign a b hSquare hnonSquare).2
      exact ⟨e, he, fun _ => hCert⟩
  exact exists_regularBlocks_projector_of_kernelProjector η n D e he hCert

end FiniteExtensionModel

end JannsenWingberg
