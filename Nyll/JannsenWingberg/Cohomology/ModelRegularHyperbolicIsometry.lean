/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularPerfectCup
public import Nyll.JannsenWingberg.Cohomology.ModelRegularCupCovariance
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedHyperbolic
public import Nyll.JannsenWingberg.Cohomology.ModelRegularNondegenerate
public import Nyll.JannsenWingberg.Cohomology.ModelRegularHyperbolic
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveIsotropicProjection
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerRegularLifting
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RepresentationTheory.Basic

/-! # A hyperbolic isometry for the actual marked model regular cup -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open scoped MonoidAlgebra

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p h
local notation "X" => markedPreimage π J
local notation "H" => ContinuousH1ZMod (p := p) (G := X)

local instance instMarkedRegularIsometryTopologicalGroup
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : A →ₜ* B) (K : OpenNormalSubgroup B) :
    IsTopologicalGroup (markedPreimage v K) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v K : Subgroup A)))

/-- The actual marked regular cup has an equivariant hyperbolic isometry for
the given trace. Its projective Lagrangian is constructed from the computed
model projector, with no assumed Lagrangian or model duality theorem. -/
theorem exists_modelRegularCup_hyperbolicIsometry (hp : 2 < p) [Finite Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (hOrder : orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom h) = p - 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p)
    (htr : Function.Injective tr) :
    let C := ZMod.ringEquivCongr (pow_one p)
    let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    let η := (Units.map C.toMonoidHom).comp (invMonoidHom.comp χ₀)
    let ρ := Representation.leftRegular (ZMod p) Δ
    let r (a : (ZMod p)[Δ]) := E.symm (0, 0, fun δ => a.coeff δ)
    ∀ τ : Representation (ZMod p) Δ (ZMod p),
      (∀ g z, τ g z = (η g : ZMod p) * z) →
      ∃ L : Subrepresentation ρ, Module.Projective (ZMod p)[Δ] L.toRepresentation.asModule ∧
        ∃ e : (Representation.hyperbolic τ L.toRepresentation).Equiv ρ,
          ∀ x y, tr (continuousH1CupClassLifted (r (e x)) (r (e y))) =
            Representation.hyperbolicForm x y := by
  classical
  intro C χ₀ η ρ r τ hτ
  let : Fintype Δ := Fintype.ofFinite Δ
  let R := ZMod p
  let A := R[Δ]
  let V := Δ → R
  let c : A ≃ₗ[R] V := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R Δ)
  have hc (a : A) (δ : Δ) : c a δ = a.coeff δ := rfl
  have hcAct (g : Δ) (a : A) : c (ρ g a) = fun δ => c a (g⁻¹ * δ) := by
    funext δ
    rw [hc, Representation.coeff_ofMulAction, ← hc]
    rfl
  have hη (g : Δ) : (η g : R) = C (↑((χ₀ g)⁻¹) : ZMod (p ^ 1)) := rfl
  obtain ⟨bF, hBF, hAltF⟩ := exists_modelRegularCup_perfectAlternatingForm p h J hp
    s hs χ hχσ hχτ hh hOrder u x₀ x₁ t₀ hu hx₀ hx₁ E hEval tr htr
  have hCovF (g : Δ) (x y : V) :
      bF (fun z => x (g⁻¹ * z)) (fun z => y (g⁻¹ * z)) = (η g : R) * bF x y := by
    rw [hBF, hBF]
    have hCup := modelRegularCup_leftTranslate p h J hp
      s hs χ hχσ hχτ hh u x₀ x₁ t₀ hu hx₀ hx₁ E hEval g x y
    rw [hCup, map_smul, hη, smul_eq_mul]
  obtain ⟨P, hP, hPAct, hPIso, hPIsoCompl⟩ := exists_modelRegularCup_hyperbolicProjector
    p h J hp s hs χ hχσ hχτ hh hOrder u x₀ x₁ t₀ hu hx₀ hx₁ E hEval
  let b : A ≃ₗ[R] Module.Dual R A := c.trans (bF.trans c.dualMap)
  have hB (x y : A) : b x y = bF (c x) (c y) := rfl
  have hAlt (x : A) : b x x = 0 := hAltF (c x)
  have hCov (g : Δ) (x y : A) : b (ρ g x) (ρ g y) = (η g : R) * b x y := by
    rw [hB, hB, hcAct, hcAct]
    exact hCovF g (c x) (c y)
  let Q₀ : A →ₗ[R] A := c.symm.toLinearMap.comp (P.comp c.toLinearMap)
  have hQ (x : A) : c (Q₀ x) = P (c x) := c.apply_symm_apply _
  let Q : ρ.IntertwiningMap ρ :=
    { toLinearMap := Q₀
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        apply c.injective
        change c (Q₀ (ρ g x)) = c (ρ g (Q₀ x))
        rw [hQ, hcAct, hcAct, hQ]
        exact hPAct g⁻¹ (c x) }
  have hQIdem : Q.toLinearMap.comp Q.toLinearMap = Q.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply c.injective
    change c (Q₀ (Q₀ x)) = c (Q₀ x)
    rw [hQ, hQ]
    exact LinearMap.congr_fun hP (c x)
  have hQIso (x y : A) : b (Q x) (Q y) = 0 := by
    change b (Q₀ x) (Q₀ y) = 0
    rw [hB, hQ, hQ, hBF, hPIso, map_zero]
  have hCSub (x : A) : c (x - Q₀ x) = c x - P (c x) :=
    (c.map_sub x (Q₀ x)).trans (congrArg (c x - ·) (hQ x))
  have hQIsoCompl (x y : A) : b (x - Q x) (y - Q y) = 0 := by
    change b (x - Q₀ x) (y - Q₀ y) = 0
    rw [hB, hCSub, hCSub, hBF, hPIsoCompl, map_zero]
  have hTwo : (2 : R) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hz)
    exact (ne_of_gt hp) (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left
      (Fact.out : p.Prime).ne_one)
  have : Finite A := Finite.of_injective c c.injective
  have : Module.Projective R[Δ] ρ.asModule :=
    Module.Projective.of_equiv (Representation.ofMulActionSelfAsModuleEquiv
      (k := R) (G := Δ)).symm
  obtain ⟨hProjective, e, _, hForm⟩ :=
    Representation.exists_hyperbolic_isometry_of_isotropic_projector
      τ ρ η hτ hTwo b hAlt hCov Q hQIdem hQIso hQIsoCompl
  refine ⟨Q.range, hProjective, e, ?_⟩
  intro x y
  exact (hBF (c (e x)) (c (e y))).symm.trans (hForm x y)

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation
open scoped BigOperators MonoidAlgebra

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The native free action acts on each original free coordinate through the
left regular representation, without changing its coefficient chart. -/
theorem free_coordinate_apply
    {R : Type*} {G : Type*} {ι : Type*} [CommSemiring R] [Group G]
    (γ : G) (x : ι →₀ R[G]) (i : ι) :
    (Representation.free R G ι γ x) i = Representation.leftRegular R G γ (x i) := by
  classical
  have h : (FunLike.evalLinearMap R (ι →₀ R[G]) i).comp (Representation.free R G ι γ) =
      (Representation.leftRegular R G γ).comp (FunLike.evalLinearMap R (ι →₀ R[G]) i) := by
    apply Finsupp.lhom_ext
    intro j y
    change (Representation.free R G ι γ (Finsupp.single j y)) i =
      Representation.leftRegular R G γ ((Finsupp.single j y) i)
    rw [Representation.finsupp_single]
    by_cases hji : j = i
    · subst i
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' hji, Finsupp.single_eq_of_ne' hji, map_zero]
  exact DFunLike.congr_fun h x

private def twistedBlockPair {R Δ : Type*} [CommRing R] [Group Δ]
    (η : Δ →* Rˣ) (d : R[Δ]) : R[Δ] →ₗ[R] R[Δ] →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => (x * d * twistedGroupAlgebraStar η y).coeff 1)
    (fun x y z => by simp only [add_mul, MonoidAlgebra.coeff_add, add_apply])
    (fun r x y => by simp only [smul_mul_assoc, MonoidAlgebra.coeff_smul_apply])
    (fun x y z => by simp only [map_add, mul_add, MonoidAlgebra.coeff_add, add_apply])
    (fun r x y => by simp only [map_smul, mul_smul_comm, MonoidAlgebra.coeff_smul_apply])

private theorem twistedBlockPair_cov {R Δ : Type*} [CommRing R] [Group Δ]
    (η : Δ →* Rˣ) (γ : Δ) (d x y : R[Δ]) :
    ((MonoidAlgebra.single γ 1 * x) * d *
      twistedGroupAlgebraStar η (MonoidAlgebra.single γ 1 * y)).coeff 1 =
    (η γ : R) * (x * d * twistedGroupAlgebraStar η y).coeff 1 := by
  rw [twistedGroupAlgebraStar_mul, twistedGroupAlgebraStar_single, one_mul]
  have hProd : (MonoidAlgebra.single γ (1 : R) * x) * d *
      (twistedGroupAlgebraStar η y * MonoidAlgebra.single γ⁻¹ (η γ : R)) =
      (MonoidAlgebra.single γ 1 * (x * d * twistedGroupAlgebraStar η y)) *
        MonoidAlgebra.single γ⁻¹ (η γ : R) := by simp only [mul_assoc]
  rw [hProd, MonoidAlgebra.coeff_mul_single_apply, inv_inv, one_mul,
    MonoidAlgebra.coeff_single_mul_apply, inv_mul_cancel, one_mul, mul_comm]

private theorem twistedBlockPair_one_cov {R Δ : Type*} [CommRing R] [Group Δ]
    (η : Δ →* Rˣ) (γ : Δ) (x y : R[Δ]) :
    ((MonoidAlgebra.single γ 1 * x) *
      twistedGroupAlgebraStar η (MonoidAlgebra.single γ 1 * y)).coeff 1 =
    (η γ : R) * (x * twistedGroupAlgebraStar η y).coeff 1 := by
  simpa only [mul_one] using twistedBlockPair_cov η γ 1 x y

/-- The full residual regular block form, scaled by the unit arising from the
selected model trace, is a perfect alternating form on the native free
representation. The actual block projector constructs its projective
Lagrangian and equivariant hyperbolic isometry. -/
theorem exists_residual_regularBlocks_hyperbolicIsometry
    {p : ℕ} [Fact p.Prime] {Δ : Type*} [Group Δ] [Finite Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ]
    (hp : 2 < p) (n f : ℕ) (η : Δ →* (ZMod p)ˣ) (σ τ : Δ) (a b : ℤ)
    (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f))
    (hOdd : n % 2 ≠ 0 → Odd f ∧ η τ ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(η (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p))) (scale : (ZMod p)ˣ) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let U := t ^ (p + 1)
    let V := s * t ^ a
    let W := s * t ^ b
    let Z := t ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup Δ) * (p - 1)
    let i := MonoidAlgebra.of R Δ
    let avg (g : Δ) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let c₀ := i U + i V * avg U + (i W + i Z) * avg V * avg U
    let q₀ := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c₀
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
    let M := Fin n →₀ R[Δ]
    let ρ := Representation.free R Δ (Fin n)
    ∀ target : Representation R Δ R,
      (∀ γ z, target γ z = (η γ : R) * z) →
      ∃ form : M ≃ₗ[R] Module.Dual R M,
        (∀ x y, form x y = (scale : R) * pair (fun j => x j) (fun j => y j)) ∧
        (∀ x, form x x = 0) ∧
        (∀ γ x y, form (ρ γ x) (ρ γ y) = (η γ : R) * form x y) ∧
        ∃ L : Subrepresentation ρ,
          Module.Projective R[Δ] L.toRepresentation.asModule ∧
          ∃ e : (Representation.hyperbolic (V := L.toSubmodule) target L.toRepresentation).Equiv ρ,
            ∀ x y, form (e x) (e y) = Representation.hyperbolicForm x y := by
  classical
  intro R s t U V W Z N i avg c₀ q₀ D pad pair M ρ target hTarget
  let : Fintype Δ := Fintype.ofFinite Δ
  let A := Fin n → R[Δ]
  let S := twistedGroupAlgebraStar η
  let pairD := twistedBlockPair η
  have hPairD (d x y : R[Δ]) : pairD d x y = (x * d * S y).coeff 1 := rfl
  let ev (j : ℕ) : A →ₗ[R] R[Δ] :=
    if hj : j < n then LinearMap.proj (⟨j, hj⟩ : Fin n) else 0
  have hEv (j : ℕ) (x : A) : ev j x = pad x j := by
    dsimp only [ev, pad]
    split_ifs <;> rfl
  let form₀ : A →ₗ[R] Module.Dual R A :=
    (if n % 2 = 0 then 0 else (pairD D).compl₁₂ (ev 0) (ev 0)) +
      ∑ j ∈ Finset.range (n / 2),
        ((pairD 1).compl₁₂ (ev (n % 2 + 2 * j)) (ev (n % 2 + 2 * j + 1)) -
          (pairD 1).compl₁₂ (ev (n % 2 + 2 * j + 1)) (ev (n % 2 + 2 * j)))
  have hForm₀ (x y : A) : form₀ x y = pair x y := by
    dsimp only [form₀, pair]
    rw [LinearMap.add_apply, LinearMap.add_apply]
    apply congrArg₂ (· + ·)
    · split_ifs with hn
      · rfl
      · rw [LinearMap.compl₁₂_apply, hPairD, hEv, hEv]
    · rw [LinearMap.sum_apply, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp only [LinearMap.sub_apply, LinearMap.compl₁₂_apply, hPairD, hEv,
        mul_one, MonoidAlgebra.coeff_sub, sub_apply, S]
  let formA : A →ₗ[R] Module.Dual R A := (scale : R) • form₀
  have hFormA (x y : A) : formA x y = (scale : R) * pair x y := by
    change (scale : R) * form₀ x y = _
    rw [hForm₀]
  have hInj : Function.Injective formA := by
    apply (injective_iff_map_eq_zero formA).mpr
    intro x hx
    apply eq_zero_of_residual_regularBlocks_pairing hp n f η σ τ a b hTame hOdd x
    intro y
    have hxy := DFunLike.congr_fun hx y
    change formA x y = 0 at hxy
    rw [hFormA] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left scale.ne_zero
  let coeff : R[Δ] ≃ₗ[R] (Δ → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R Δ)
  let coords : A ≃ₗ[R] (Fin n → Δ → R) := LinearEquiv.piCongrRight fun _ => coeff
  let basis : Module.Basis (Σ _ : Fin n, Δ) R A :=
    (Pi.basis (fun _ : Fin n => Pi.basisFun R Δ)).map coords.symm
  have : Finite A := Finite.of_injective coords coords.injective
  have hSurj : Function.Surjective formA :=
    (Finite.injective_iff_surjective_of_equiv basis.toDualEquiv.toEquiv).mp hInj
  let bA := LinearEquiv.ofBijective formA ⟨hInj, hSurj⟩
  have hBA (x y : A) : bA x y = (scale : R) * pair x y := hFormA x y
  have hSym (x y : R[Δ]) : (x * S y).coeff 1 = (y * S x).coeff 1 := by
    rw [coefficient_pairing_eq_sum, coefficient_pairing_eq_sum]
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg ((η z : R) * ·) (mul_comm (x.coeff z) (y.coeff z))
  have hPairSelf (x : A) : pair x x = 0 := by
    have hHead : (pad x 0 * D * S (pad x 0)).coeff 1 = 0 := by
      have h := weightedDeterminant_eq_twistedCoefficient η c₀ (pad x 0) (pad x 0)
      change (pad x 0 * D * S (pad x 0)).coeff 1 = _ at h
      exact h.trans (by simp only [sub_self, mul_zero, Finset.sum_const_zero])
    dsimp only [pair]
    rw [hHead]
    simp only [ite_self, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    rw [MonoidAlgebra.coeff_sub, sub_apply, hSym, sub_self]
  have hAltA (x : A) : bA x x = 0 := by rw [hBA, hPairSelf, mul_zero]
  have hPad (γ : Δ) (x : A) (j : ℕ) :
      pad (fun k => MonoidAlgebra.single γ 1 * x k) j =
        MonoidAlgebra.single γ 1 * pad x j := by
    dsimp only [pad]
    split_ifs with hj
    · rfl
    · exact (mul_zero _).symm
  have hCovPair (γ : Δ) (x y : A) :
      pair (fun k => MonoidAlgebra.single γ 1 * x k)
          (fun k => MonoidAlgebra.single γ 1 * y k) = (η γ : R) * pair x y := by
    dsimp only [pair]
    rw [mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · by_cases hn : n % 2 = 0
      · simp only [ite_eq_left hn, mul_zero]
      · simp only [ite_eq_right hn, hPad]
        exact twistedBlockPair_cov η γ D (pad x 0) (pad y 0)
    · apply Finset.sum_congr rfl
      intro j _
      simp only [hPad, MonoidAlgebra.coeff_sub, sub_apply, twistedBlockPair_one_cov, mul_sub]
  let chart : M ≃ₗ[R] A := Finsupp.linearEquivFunOnFinite R R[Δ] (Fin n)
  have hLeft (γ : Δ) (x : R[Δ]) :
      Representation.leftRegular R Δ γ x = MonoidAlgebra.single γ 1 * x := by
    ext δ
    rw [Representation.coeff_ofMulAction, MonoidAlgebra.coeff_single_mul_apply, one_mul]
    rfl
  have hAct (γ : Δ) (x : M) :
      chart (ρ γ x) = fun j => MonoidAlgebra.single γ 1 * chart x j := by
    funext j
    exact (free_coordinate_apply γ x j).trans (hLeft γ (x j))
  let bM : M ≃ₗ[R] Module.Dual R M := chart.trans (bA.trans chart.dualMap)
  have hBM (x y : M) : bM x y = bA (chart x) (chart y) := rfl
  have hFormula (x y : M) :
      bM x y = (scale : R) * pair (fun j => x j) (fun j => y j) := by
    rw [hBM, hBA]
    rfl
  have hAlt (x : M) : bM x x = 0 := hAltA (chart x)
  have hCov (γ : Δ) (x y : M) :
      bM (ρ γ x) (ρ γ y) = (η γ : R) * bM x y := by
    rw [hBM, hBM, hBA, hBA, hAct, hAct, hCovPair]
    ring
  obtain ⟨P, hP, hPAct, hPIso, hPIsoCompl⟩ :=
    exists_residual_regularBlocks_hyperbolicProjector hp n f η σ τ a b hTame hOdd
  change ∀ x y : A, pair (P x) (P y) = 0 at hPIso
  change ∀ x y : A, pair (x - P x) (y - P y) = 0 at hPIsoCompl
  let Q₀ : M →ₗ[R] M := chart.symm.toLinearMap.comp (P.comp chart.toLinearMap)
  have hQ (x : M) : chart (Q₀ x) = P (chart x) := chart.apply_symm_apply _
  let Q : ρ.IntertwiningMap ρ :=
    { toLinearMap := Q₀
      isIntertwining' γ := by
        apply LinearMap.ext
        intro x
        apply chart.injective
        change chart (Q₀ (ρ γ x)) = chart (ρ γ (Q₀ x))
        rw [hQ, hAct, hAct, hQ]
        exact hPAct (MonoidAlgebra.single γ 1) (chart x) }
  have hQIdem : Q.toLinearMap.comp Q.toLinearMap = Q.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply chart.injective
    change chart (Q₀ (Q₀ x)) = chart (Q₀ x)
    rw [hQ, hQ]
    exact LinearMap.congr_fun hP (chart x)
  have hQIso (x y : M) : bM (Q x) (Q y) = 0 := by
    change bM (Q₀ x) (Q₀ y) = 0
    rw [hBM, hQ, hQ, hBA, hPIso, mul_zero]
  have hCSub (x : M) : chart (x - Q₀ x) = chart x - P (chart x) :=
    (chart.map_sub x (Q₀ x)).trans (congrArg (chart x - ·) (hQ x))
  have hQIsoCompl (x y : M) : bM (x - Q x) (y - Q y) = 0 := by
    change bM (x - Q₀ x) (y - Q₀ y) = 0
    rw [hBM, hCSub, hCSub, hBA, hPIsoCompl, mul_zero]
  have hTwo : (2 : R) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hz)
    exact (ne_of_gt hp) (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left
      (Fact.out : p.Prime).ne_one)
  have : Finite M := Finite.of_injective chart chart.injective
  have : Module.Projective R[Δ] ρ.asModule := Module.Projective.of_equiv
    (Representation.finsuppLEquivFreeAsModule R Δ (Fin n))
  obtain ⟨hProjective, e, _, hForm⟩ :=
    Representation.exists_hyperbolic_isometry_of_isotropic_projector
      target ρ η hTarget hTwo bM hAlt hCov Q hQIdem hQIso hQIsoCompl
  exact ⟨bM, hFormula, hAlt, hCov, Q.range, hProjective, e, hForm⟩


section IntegralModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The actual full regular cup under the original marked chart and selected
integral trace has a compatible perfect residual form on the literal native
free reduction. Both forms are alternating and inverse-cyclotomic covariant;
the original odd block constructs the residual projective hyperbolic chart. -/
theorem exists_integral_modelRegularCup_nativeReduction
    (hp : 2 < p) (hDepth : 0 < depth) {M₀ : ℕ} (hM : 0 < M₀) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M₀ k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R))
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M₀ k))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (htr : Function.Injective tr) :
    let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
    let ηp := (Units.map red.toMonoidHom).comp χ⁻¹
    let σ := quotientProj J (TamePresentation.sigma (p ^ f))
    let τ := quotientProj J (TamePresentation.tau (p ^ f))
    (n % 2 ≠ 0 → Odd f ∧ ηp τ ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(ηp (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(ηp (σ * τ ^ b) : ZMod p))) →
    let M := Fin n →₀ R[Δ]
    let Mp := Fin n →₀ (ZMod p)[Δ]
    let ρ := Representation.free R Δ (Fin n)
    let ρp := Representation.free (ZMod p) Δ (Fin n)
    let r (z : M) : H := E.symm (0, 0, fun i δ => (z i).coeff δ)
    let rP := Representation.primePowerFreeReduction hDepth Δ (Fin n)
    ∀ target : Representation (ZMod p) Δ (ZMod p),
      (∀ γ z, target γ z = (ηp γ : ZMod p) * z) →
      ∃ C : M ≃ₗ[R] Module.Dual R M,
        (∀ v w, C v w = tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
          (r v) (r w))) ∧ C.toLinearMap.IsAlt ∧
        (∀ γ v w, C (ρ γ v) (ρ γ w) = (↑((χ γ)⁻¹) : R) * C v w) ∧
        ∃ cp : Mp ≃ₗ[ZMod p] Module.Dual (ZMod p) Mp,
          cp.toLinearMap.IsAlt ∧
          (∀ γ v w, cp (ρp γ v) (ρp γ w) = (ηp γ : ZMod p) * cp v w) ∧
          (∀ v w, red (C v w) = cp (rP v) (rP w)) ∧
          ∃ L : Subrepresentation ρp,
            Module.Projective (ZMod p)[Δ] L.toRepresentation.asModule ∧
            ∃ e : (Representation.hyperbolic
                (V := L.toSubmodule) target L.toRepresentation).Equiv ρp,
              ∀ v w, cp (e v) (e w) = Representation.hyperbolicForm v w := by
  classical
  intro red ηp σ τ hOdd M Mp ρ ρp r rP target hTarget
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let t₀ := TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M₀ k
  let coeff : R[Δ] ≃ₗ[R] (Δ → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R Δ)
  let chart : M ≃ₗ[R] (Fin n → Δ → R) :=
    (Finsupp.linearEquivFunOnFinite R R[Δ] (Fin n)).trans
      (LinearEquiv.piCongrRight fun _ => coeff)
  have hChart (v : M) (i : Fin n) (δ : Δ) : chart v i δ = (v i).coeff δ := rfl
  have hChartAction (γ : Δ) (v : M) :
      chart (ρ γ v) = fun i δ => chart v i (γ⁻¹ * δ) := by
    funext i δ
    rw [hChart, hChart, free_coordinate_apply, Representation.coeff_ofMulAction]
    rfl
  obtain ⟨B, hB, hBAlt⟩ := exists_integral_modelRegularCup_perfectAlternatingForm
    p f n depth hf g β a b J hp hDepth reps hReps χ hχσ hχτ hβ
      u x t₀ hu hx E hEval tr htr hOdd
  have hBAction (γ : Δ) (v w : Fin n → Δ → R) :
      B (fun i δ => v i (γ⁻¹ * δ)) (fun i δ => w i (γ⁻¹ * δ)) =
        (↑((χ γ)⁻¹) : R) * B v w := by
    rw [hB, hB]
    have hCup := integral_modelRegularCup_leftTranslate p f n depth hf g β a b J hp
      reps hReps χ hχσ hχτ hβ u x t₀ hu hx E hEval γ v w
    rw [hCup, map_smul, smul_eq_mul]
  let C : M ≃ₗ[R] Module.Dual R M := chart.trans (B.trans chart.dualMap)
  have hCChart (v w : M) : C v w = B (chart v) (chart w) := rfl
  have hC (v w : M) : C v w =
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r v) (r w)) :=
    (hCChart v w).trans (hB (chart v) (chart w))
  have hCAlt : C.toLinearMap.IsAlt := fun v => hBAlt (chart v)
  have hCAction (γ : Δ) (v w : M) :
      C (ρ γ v) (ρ γ w) = (↑((χ γ)⁻¹) : R) * C v w := by
    rw [hCChart, hCChart, hChartAction, hChartAction]
    exact hBAction γ (chart v) (chart w)
  obtain ⟨scale, hReduction⟩ := exists_modelRegularCup_residual_groupRingFormula
    p f n depth hf g β a b J hp hDepth hM k hJ reps hReps χ hχσ hχτ hβ
      u x hu hx E hEval tr htr
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change quotientProj J (TamePresentation.sigma (p ^ f)) *
      quotientProj J (TamePresentation.tau (p ^ f)) *
      (quotientProj J (TamePresentation.sigma (p ^ f)))⁻¹ =
        quotientProj J (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  obtain ⟨cp, hCp, hCpAlt, hCpAction, L, hLProjective, e, hForm⟩ :=
    exists_residual_regularBlocks_hyperbolicIsometry hp n f ηp σ τ a b hTame hOdd
      scale target hTarget
  refine ⟨C, hC, hCAlt, hCAction, cp, hCpAlt, hCpAction, ?_, L, hLProjective, e, hForm⟩
  intro v w
  rw [hC, hCp]
  simpa only [rP, Representation.primePowerFreeReduction_apply] using
    hReduction (fun i => v i) (fun i => w i)

end IntegralModel

end JannsenWingberg.FiniteExtensionModel
