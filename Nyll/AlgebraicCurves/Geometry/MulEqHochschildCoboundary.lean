/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.TableAlgebra
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Discriminant

public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallySmoothLinearMapEq

/-!
# Killing a symmetric two-cocycle over a polynomial order

A nonzero discriminant excludes the zero trace on the generic fibre.
Split the cocycle there, then clear denominators on the images of the basis
in the localized order before taking polynomial coordinates.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs.Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero

open Polynomial
open scoped nonZeroDivisors

universe u v

noncomputable section

namespace GenH2Sol

section Coord

variable {R : Type*} [CommRing R] {N : ℕ}

export _root_.TableAlgebra (cst cst_apply sum3_rot sum4_rot cst_cst_left cst_cst_right
  cst_comm_of cst_single_left cst_single_single)

/-- Contract two coefficient vectors along the middle index. -/
def pairSum (a b : Fin (N + 1) → R) : R := ∑ k, a k * b k

/-- The Hochschild differential of a one-cochain. -/
def D1 (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (lam : Fin (N + 1) → Fin (N + 1) → R)
    (i j m : Fin (N + 1)) : R :=
  pairSum (lam j) (fun k => γ i k m) - pairSum (γ i j) (fun k => lam k m) +
    pairSum (lam i) (fun k => γ k j m)

/-- The four contractions defining the differential of a two-cochain. -/
def D2 (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j l m : Fin (N + 1)) : R :=
  pairSum (φ j l) (fun k => γ i k m) - pairSum (γ i j) (fun k => φ k l m) +
    pairSum (γ j l) (fun k => φ i k m) - pairSum (φ i j) (fun k => γ k l m)

private theorem scaleLeft (c : R) (a b : Fin (N + 1) → R) :
    pairSum (c • a) b = c * pairSum a b := by
  simp only [pairSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem scaleRight (c : R) (a b : Fin (N + 1) → R) :
    pairSum a (c • b) = c * pairSum a b := by
  rw [pairSum, pairSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem D1_smul (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (c : R)
    (lam : Fin (N + 1) → Fin (N + 1) → R) (i j m : Fin (N + 1)) :
    D1 γ (c • lam) i j m = c * D1 γ lam i j m := by
  change pairSum (c • lam j) (fun k => γ i k m) -
      pairSum (γ i j) (c • fun k => lam k m) +
      pairSum (c • lam i) (fun k => γ k j m) = _
  rw [scaleLeft, scaleRight, scaleLeft, D1, mul_add, mul_sub]

theorem D1_neg (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (lam : Fin (N + 1) → Fin (N + 1) → R) (i j m : Fin (N + 1)) :
    D1 γ (-lam) i j m = -D1 γ lam i j m := by
  simpa only [neg_one_smul, neg_one_mul] using D1_smul γ (-1) lam i j m

private theorem pairSum_map {S : Type*} [CommRing S] (f : R →+* S)
    (a b : Fin (N + 1) → R) :
    f (pairSum a b) = pairSum (fun i => f (a i)) (fun i => f (b i)) := by
  unfold pairSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul f _ _

theorem D1_map {R' : Type*} [CommRing R'] (f : R →+* R')
    (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (lam : Fin (N + 1) → Fin (N + 1) → R)
    (i j m : Fin (N + 1)) :
    f (D1 γ lam i j m) = D1 (fun i j k => f (γ i j k)) (fun i m => f (lam i m)) i j m := by
  rw [D1, D1, map_add, map_sub, pairSum_map, pairSum_map, pairSum_map]

theorem D2_map {R' : Type*} [CommRing R'] (f : R →+* R')
    (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j l m : Fin (N + 1)) :
    f (D2 γ φ i j l m) = D2 (fun i j k => f (γ i j k)) (fun i j k => f (φ i j k)) i j l m := by
  rw [D2, D2, map_sub, map_add, map_sub, pairSum_map, pairSum_map, pairSum_map, pairSum_map]

theorem hd2_expand (γ φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (X Y Z : Fin (N + 1) → R) (s : Fin (N + 1)) :
    cst γ X (cst φ Y Z) s - cst φ (cst γ X Y) Z s + cst φ X (cst γ Y Z) s -
        cst γ (cst φ X Y) Z s =
      ∑ k, ∑ l, ∑ t, X k * Y l * Z t * D2 γ φ k l t s := by
  rw [cst_cst_right, cst_cst_left, cst_cst_right, cst_cst_left]
  simp only [D2, pairSum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end Coord

section Based

variable {L : Type*} [Field L] {F : Type*} [CommRing F] [Algebra L F] {N : ℕ}
  (bF : Module.Basis (Fin (N + 1)) L F)
  (γL : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → L)
  (hγL : ∀ i j m, bF.repr (bF i * bF j) m = γL i j m)

theorem repr_sum_smul (c : Fin (N + 1) → L) (m : Fin (N + 1)) :
    bF.repr (∑ k, c k • bF k) m = c m := by
  rw [← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

theorem repr_basis_eq_single (i : Fin (N + 1)) :
    (fun k => bF.repr (bF i) k) = (Pi.single i 1 : Fin (N + 1) → L) := by
  funext k
  rw [bF.repr_self, Finsupp.single_apply, Pi.single_apply]

include hγL in
theorem repr_mul (x y : F) (m : Fin (N + 1)) :
    bF.repr (x * y) m = cst γL (fun i => bF.repr x i) (fun j => bF.repr y j) m := by
  have expand := congrArg₂ (fun u v : F => bF.repr (u * v) m) (bF.sum_repr x) (bF.sum_repr y)
  simp only [Finset.sum_mul_sum, map_sum, sum_apply, smul_mul_smul_comm,
    map_smul, smul_apply, smul_eq_mul, hγL] at expand
  exact expand.symm

/-- Transport the coordinate operation through the frame. -/
def Ψf (ψL : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → L) (x y : F) : F :=
  bF.equivFun.symm (cst ψL (bF.equivFun x) (bF.equivFun y))

variable (ψL : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → L)

theorem Ψf_repr (x y : F) (m : Fin (N + 1)) :
    bF.repr (Ψf bF ψL x y) m = cst ψL (fun i => bF.repr x i) (fun j => bF.repr y j) m :=
  congrFun (bF.equivFun.apply_symm_apply _) m

theorem Ψf_add_left (x₁ x₂ y : F) : Ψf bF ψL (x₁ + x₂) y = Ψf bF ψL x₁ y + Ψf bF ψL x₂ y := by
  rw [Ψf, Ψf, Ψf, map_add, TableAlgebra.cst_add_left, map_add]

theorem Ψf_smul_left (c : L) (x y : F) : Ψf bF ψL (c • x) y = c • Ψf bF ψL x y := by
  rw [Ψf, Ψf, map_smul, TableAlgebra.cst_smul_left, map_smul]

theorem Ψf_symm (hψLc : ∀ i j k, ψL i j k = ψL j i k) (x y : F) :
    Ψf bF ψL x y = Ψf bF ψL y x := by
  exact congrArg bF.equivFun.symm (cst_comm_of ψL hψLc _ _)

/-- The normalized symmetric cochain, bundled as a bilinear map. -/
def ΨL (hψLc : ∀ i j k, ψL i j k = ψL j i k) : F →ₗ[L] F →ₗ[L] F :=
  LinearMap.mk₂ L (Ψf bF ψL) (Ψf_add_left bF ψL) (Ψf_smul_left bF ψL)
    (fun x u v => by rw [Ψf, Ψf, Ψf, map_add, TableAlgebra.cst_add_right, map_add])
    (fun r x y => (Ψf_symm bF ψL hψLc x _).trans ((Ψf_smul_left bF ψL r y x).trans
      (congrArg (r • ·) (Ψf_symm bF ψL hψLc y x))))

theorem ΨL_apply (hψLc : ∀ i j k, ψL i j k = ψL j i k) (x y : F) :
    ΨL bF ψL hψLc x y = Ψf bF ψL x y := rfl

theorem ΨL_one (hψLc : ∀ i j k, ψL i j k = ψL j i k) (hone : bF 0 = 1)
    (hψL1 : ∀ j k, ψL 0 j k = 0) (y : F) : ΨL bF ψL hψLc 1 y = 0 := by
  rw [ΨL_apply, Ψf, ← hone, ← map_zero bF.equivFun.symm]
  apply congrArg bF.equivFun.symm
  funext k
  change cst ψL (fun i => bF.repr (bF 0) i) _ k = 0
  simp only [repr_basis_eq_single, cst_single_left, hψL1, mul_zero, Finset.sum_const_zero]

include hγL in
theorem ΨL_coc (hψLc : ∀ i j k, ψL i j k = ψL j i k) (hγLc : ∀ i j k, γL i j k = γL j i k)
    (hD2 : ∀ i j l m, D2 γL ψL i j l m = 0) (x y z : F) :
    x • ΨL bF ψL hψLc y z - ΨL bF ψL hψLc (x * y) z + ΨL bF ψL hψLc x (y * z) -
      z • ΨL bF ψL hψLc x y = 0 := by
  apply bF.repr.injective
  apply Finsupp.ext
  intro m
  simp only [smul_eq_mul, ΨL_apply, map_sub, map_add, map_zero, sub_apply,
    add_apply, zero_apply, repr_mul bF γL hγL, Ψf_repr]
  rw [cst_comm_of γL hγLc (fun k => bF.repr z k), hd2_expand]
  simp only [hD2, mul_zero, Finset.sum_const_zero]

private theorem linearOnProduct (l : F →ₗ[L] F) (x : F) (m : Fin (N + 1)) :
    bF.repr (l x) m = ∑ i, bF.repr x i * bF.repr (l (bF i)) m := by
  have evaluated := congrArg (fun v => bF.repr (l v) m) (bF.sum_repr x)
  simpa only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    using evaluated.symm

include hγL in
theorem key (hψLc : ∀ i j k, ψL i j k = ψL j i k) (hγLc : ∀ i j k, γL i j k = γL j i k)
    (l : F →ₗ[L] F)
    (hl : ∀ x y, ΨL bF ψL hψLc x y = l (x * y) - x • l y - y • l x) (i j m : Fin (N + 1)) :
    ψL i j m = -D1 γL (fun i m => bF.repr (l (bF i)) m) i j m := by
  have left (r s : Fin (N + 1)) : bF.repr (bF r • l (bF s)) m =
      pairSum (fun q => bF.repr (l (bF s)) q) (fun q => γL r q m) := by
    rw [smul_eq_mul, repr_mul bF γL hγL, repr_basis_eq_single, cst_single_left, pairSum]
  have swap : (fun q => γL j q m) = fun q => γL q j m := funext fun q => hγLc j q m
  have value := congrArg (fun x => bF.repr x m) (hl (bF i) (bF j))
  simp only [ΨL_apply, Ψf_repr, repr_basis_eq_single, cst_single_single, map_sub,
    sub_apply, left, linearOnProduct bF l (bF i * bF j) m, hγL] at value
  rw [value, swap]
  simp only [D1, pairSum]
  ring

end Based

section Main

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {K : Type u} [Field K] {n : ℕ} {B : Type v} [CommRing B] [IsDomain B] [IsIntegrallyClosed
  B]
  [Algebra K[X] B]

private theorem separable_of_nonzero_discr {L F : Type*} [Field L] [Field F]
    [Algebra L F] [FiniteDimensional L F] (e : Module.Basis (Fin (n + 1)) L F)
    (hne : Algebra.discr L e ≠ 0) : Algebra.IsSeparable L F := by
  by_contra bad
  have zero : Algebra.traceMatrix L e = 0 := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.trace_eq_zero_of_not_isSeparable bad, LinearMap.zero_apply, Matrix.zero_apply]
  exact hne (by rw [Algebra.discr_def, zero, Matrix.det_zero])

theorem main (b : Module.Basis (Fin (n + 1)) K[X] B) (hb0 : b 0 = 1)
    (hdisc : Algebra.discr K[X] b ≠ 0)
    (ψ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hψ1 : ∀ j k, ψ 0 j k = 0) (hψc : ∀ i j k, ψ i j k = ψ j i k)
    (hψa : ∀ i j l m, D2 (fun i j k => b.repr (b i * b j) k) ψ i j l m = 0) :
    ∃ u : K[X], u ≠ 0 ∧ ∃ lam : Fin (n + 1) → Fin (n + 1) → K[X], (∀ m, lam 0 m = 0) ∧
      ∀ i j m, u * ψ i j m = D1 (fun i j k => b.repr (b i * b j) k) lam i j m := by
  classical
  let L := FractionRing K[X]
  let F := FractionRing B
  have finB := Module.Finite.of_basis b
  have freeB := Module.Free.of_basis b
  have : FaithfulSMul K[X] B := inferInstance
  have : Algebra.IsIntegral K[X] B := inferInstance
  have : IsIntegralClosure B K[X] F := IsIntegralClosure.of_isIntegrallyClosed B K[X] F
  have : Algebra.IsAlgebraic L F := isAlgebraic_of_isFractionRing (R := K[X]) (S := B) L F
  have : IsLocalization (Algebra.algebraMapSubmonoid B K[X]⁰) F :=
    IsIntegralClosure.isLocalization K[X] L F B
  let e : Module.Basis (Fin (n + 1)) L F := b.localizationLocalization L K[X]⁰ F
  let ι := algebraMap K[X] L
  have finite := Module.Finite.of_basis e
  have sep : Algebra.IsSeparable L F := by
    apply separable_of_nonzero_discr e
    rw [Algebra.discr_localizationLocalization K[X] K[X]⁰ F b]
    exact fun h => hdisc ((IsFractionRing.injective K[X] L) (h.trans (map_zero
      (algebraMap K[X] L)).symm))
  have : Algebra.FormallyEtale L F := Algebra.FormallyEtale.of_isSeparable L F
  let γ i j k := ι (b.repr (b i * b j) k)
  let φ i j k := ι (ψ i j k)
  have mulTable (i j m) : e.repr (e i * e j) m = γ i j m := by
    simp only [e, Module.Basis.localizationLocalization_apply, ← map_mul,
      Module.Basis.localizationLocalization_repr_algebraMap, γ, ι]
  have one : e 0 = 1 := by rw [Module.Basis.localizationLocalization_apply, hb0, map_one]
  have symm (i j k) : φ i j k = φ j i k := congrArg ι (hψc i j k)
  have comm (i j k) : γ i j k = γ j i k := by
    rw [← mulTable, ← mulTable, mul_comm]
  have coc (i j l m) : D2 γ φ i j l m = 0 :=
    (D2_map ι (fun a b' c => b.repr (b a *
      b b') c) ψ i j l m).symm.trans ((congrArg ι (hψa i j l m)).trans (map_zero ι))
  obtain ⟨d, d1, split⟩ :=
    Algebra.FormallySmooth.exists_linearMap_eq_of_symmetric_hochschild_two_cocycle L F F
      (ΨL e φ symm) (Ψf_symm e φ symm)
      (ΨL_one e φ symm one (fun j k => (congrArg ι (hψ1 j k)).trans (map_zero ι)))
      (ΨL_coc e γ mulTable φ symm comm coc)
  -- A single multiplier makes all images of basis vectors integral.
  obtain ⟨⟨_, u, hu, rfl⟩, clear⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Algebra.algebraMapSubmonoid B K[X]⁰)
      (fun i => -d (e i))
  choose lift lift_eq using fun i => clear i
  let coeffs i m := b.repr (lift i) m
  let δ i m := e.repr (d (e i)) m
  have scalars (i m) : ι (coeffs i m) = ι u * -δ i m := by
    change algebraMap K[X] L (b.repr (lift i) m) = _
    rw [← Module.Basis.localizationLocalization_repr_algebraMap L K[X]⁰ F b]
    change e.repr (algebraMap B F (lift i)) m = _
    have scaled : algebraMap B F (lift i) = ι u • -d (e i) := by
      rw [lift_eq i]
      exact (algebraMap_smul B u _).trans (algebraMap_smul L u _).symm
    rw [scaled, map_smul, map_neg, smul_apply, neg_apply, smul_eq_mul]
  have inject : Function.Injective ι := IsFractionRing.injective K[X] L
  refine ⟨u, nonZeroDivisors.ne_zero hu, coeffs, ?_, ?_⟩
  · intro m
    apply inject
    rw [scalars, map_zero]
    simp only [δ, one, d1, map_zero, zero_apply, neg_zero, mul_zero]
  · intro i j m
    apply inject
    have hscalar : (fun i m => ι (coeffs i m)) = ι u • -δ := funext fun i => funext (scalars i)
    rw [map_mul, D1_map, hscalar, D1_smul, D1_neg]
    exact congrArg (ι u * ·) (key e γ mulTable φ symm comm d split i j m)

end Main

end GenH2Sol

end

theorem _root_.AlgebraicCurve.exists_mul_eq_hochschild_coboundary_of_discr_ne_zero
    (K : Type u) [Field K] (n : ℕ) (B : Type v) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra K[X] B] (b : Module.Basis (Fin (n + 1)) K[X] B) (hb0 : b 0 = 1)
    (hdisc : Algebra.discr K[X] b ≠ 0)
    (ψ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hψ1 : ∀ j k, ψ 0 j k = 0) (hψc : ∀ i j k, ψ i j k = ψ j i k)
    (hψa : ∀ i j l m, (∑ k, ψ j l k * b.repr (b i * b k) m) - (∑ k, b.repr (b i * b j) k * ψ k l m)
      +
        (∑ k, b.repr (b j * b l) k * ψ i k m) - (∑ k, ψ i j k * b.repr (b k * b l) m) = 0) :
    ∃ u : K[X], u ≠ 0 ∧ ∃ lam : Fin (n + 1) → Fin (n + 1) → K[X], (∀ m, lam 0 m = 0) ∧
      ∀ i j m, u * ψ i j m = (∑ k, lam j k * b.repr (b i * b k) m) -
        (∑ k, b.repr (b i * b j) k * lam k m) + (∑ k, lam i k * b.repr (b k * b j) m) :=
  GenH2Sol.main b hb0 hdisc ψ hψ1 hψc hψa
end AlgebraicCurves.Geometry.Proofs.Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero
end ProofImplementation
