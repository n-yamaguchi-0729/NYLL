/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.TableAlgebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.AlgebraLiftBasisSurjective
public import Nyll.AlgebraicCurves.Geometry.BoundedTwoCochainLocalCoboundaries
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Ideal

/-!
# A local solution from a monogenic fibre

Lift the localized algebra in its given basis. Its product differs from the
proposed table by a multiple of the kernel generator. Reducing the resulting
linearized associativity equation gives a normalized cocycle correction in
the local polynomial ring. Only that correction needs a common denominator.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs
namespace Exists_local_coboundary_of_smallExtension_of_monogenic_fibre

open Polynomial

universe u v w w'

noncomputable section

namespace LocCobSol

section TableAlgebra

export _root_.TableAlgebra (cst cst_apply sum3_rot sum4_rot cst_comm_of cst_add_left
  cst_add_right cst_smul_left cst_zero_left cst_single_single cst_unit_left)

/-- Structure constants of a commutative unital multiplication table. -/
abbrev Table (R : Type*) [CommRing R] (N : ℕ) :=
  _root_.TableAlgebra.Table R N

namespace Table

export _root_.TableAlgebra.Table (mk γ unit comm assoc)

end Table

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The algebra with the given multiplication table. -/
abbrev TAlg (T : Table R N) := _root_.TableAlgebra.TAlg T

namespace TAlg

export _root_.TableAlgebra.TAlg (mk coord equiv addEquiv linearEquiv basis coord_add coord_zero
  coord_neg coord_sub coord_smul coord_mk linearEquiv_apply linearEquiv_symm_apply
  coord_sum coord_mul coord_one mul_comm' mul_assoc' one_mul' smul_mul_assoc'
  basis_apply coord_basis basis_repr_apply basis_zero basis_mul_basis_coord
  repr_basis_mul_basis algebraMap_coord eq_sum_coord_smul_basis instAddCommGroup
  instModule instOne instMul instCommRing instAlgebra)

attribute [scoped instance]
  _root_.TableAlgebra.TAlg.instAddCommGroup _root_.TableAlgebra.TAlg.instModule
  _root_.TableAlgebra.TAlg.instOne _root_.TableAlgebra.TAlg.instMul
  _root_.TableAlgebra.TAlg.instCommRing _root_.TableAlgebra.TAlg.instAlgebra

@[scoped ext] theorem ext (T : Table R N) {x y : TAlg T}
    (h : coord x = coord y) : x = y :=
  _root_.TableAlgebra.TAlg.ext T h

attribute [scoped simp] coord_add coord_zero coord_neg coord_sub coord_smul coord_mk
  linearEquiv_apply linearEquiv_symm_apply coord_mul coord_one

end TAlg

section OfBasis

variable {C : Type*} [CommRing C] [Algebra R C] (e : Module.Basis (Fin (N + 1)) R C)

private theorem product_coeff (a b : C) (m : Fin (N + 1)) :
    e.repr (a * b) m = ∑ k, e.repr a k * e.repr (e k * b) m := by
  let L := e.repr.toLinearMap.comp (LinearMap.mulRight R b)
  have expand := congrArg L (e.sum_repr a)
  rw [map_sum] at expand
  have entry := congrArg (fun z : Fin (N + 1) →₀ R => z m) expand
  rw [sum_apply] at entry
  simp only [map_smul, smul_apply, smul_eq_mul] at entry
  exact entry.symm

theorem repr_mul_unit (he : e 0 = 1) (j k : Fin (N + 1)) :
    e.repr (e 0 * e j) k = if j = k then 1 else 0 := by
  simpa only [he, one_mul, Finsupp.single_apply, eq_comm (a := k) (b := j)] using
    congrArg (fun v : Fin (N + 1) →₀ R => v k) (e.repr_self j)

theorem repr_mul_comm (i j k : Fin (N + 1)) : e.repr (e i * e j) k = e.repr (e j * e i) k := by
  exact congrArg (fun a => e.repr a k) (mul_comm _ _)

theorem repr_mul_expand_left (i j l m : Fin (N + 1)) :
    e.repr (e i * e j * e l) m = ∑ k, e.repr (e i * e j) k * e.repr (e k * e l) m := by
  exact product_coeff e _ _ m

theorem repr_mul_expand_right (i j l m : Fin (N + 1)) :
    e.repr (e i * (e j * e l)) m = ∑ k, e.repr (e j * e l) k * e.repr (e i * e k) m := by
  rw [mul_comm (e i), product_coeff]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (fun a => e.repr (e j * e l) k * a) (repr_mul_comm e k i m)

theorem repr_mul_assoc (i j l m : Fin (N + 1)) :
    ∑ k, e.repr (e i * e j) k * e.repr (e k * e l) m =
      ∑ k, e.repr (e j * e l) k * e.repr (e i * e k) m := by
  exact (repr_mul_expand_left e i j l m).symm.trans
    ((congrArg (fun a => e.repr a m) (mul_assoc _ _ _)).trans (repr_mul_expand_right e i j l m))

/-- Coordinates of multiplication in a frame containing the unit. -/
def tableOfBasis (he : e 0 = 1) : Table R N :=
  ⟨fun i j => fun k => e.repr (e i * e j) k, repr_mul_unit e he,
    repr_mul_comm e, repr_mul_assoc e⟩

@[scoped simp] theorem tableOfBasis_γ (he : e 0 = 1) (i j k : Fin (N + 1)) :
    (_root_.TableAlgebra.Table.γ (tableOfBasis e he)) i j k = e.repr (e i * e j) k := rfl

end OfBasis

/-- Apply a ring homomorphism to the structure constants of a multiplication table. -/
def Table.map {R' : Type*} [CommRing R'] (T : Table R N) (f : R →+* R') : Table R' N where
  γ i j k := f ((_root_.TableAlgebra.Table.γ T) i j k)
  unit j k := by
    by_cases eq : j = k
    · rw [_root_.TableAlgebra.Table.unit T, ite_eq_left eq, ite_eq_left eq, map_one]
    · rw [_root_.TableAlgebra.Table.unit T, ite_eq_right eq, ite_eq_right eq, map_zero]
  comm i j k := congrArg f (_root_.TableAlgebra.Table.comm T i j k)
  assoc i j l m := by
    simp only [← map_mul, ← map_sum]
    exact congrArg f (_root_.TableAlgebra.Table.assoc T i j l m)

@[scoped simp] theorem Table.map_γ {R' : Type*} [CommRing R'] (T : Table R N) (f : R →+* R')
    (i j k : Fin (N + 1)) :
    (_root_.TableAlgebra.Table.γ (T.map f)) i j k =
      f ((_root_.TableAlgebra.Table.γ T) i j k) := rfl

end TableAlgebra

open scoped LocCobSol.TAlg

section Homs

variable {R : Type*} [CommRing R] {N : ℕ}

theorem cst_map {R₂ : Type*} [CommRing R₂] (f : R →+* R₂)
    (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (x y : Fin (N + 1) → R) (m : Fin (N + 1)) :
    f (cst γ x y m) = cst (fun i j k => f (γ i j k)) (fun i => f (x i)) (fun j => f (y j)) m := by
  rw [cst_apply, map_sum, cst_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul]

variable {C : Type*} [CommRing C] [Algebra R C] (e : Module.Basis (Fin (N + 1)) R C)

theorem repr_mul_eq_cst (x y : C) (m : Fin (N + 1)) :
    e.repr (x * y) m = cst (fun i j k => e.repr (e i * e j) k) (fun i => e.repr x i)
      (fun j => e.repr y j) m := by
  have values := congrArg₂ (fun a b : C => e.repr (a * b) m) (e.sum_repr x) (e.sum_repr y)
  simp only [Finset.sum_mul_sum, map_sum, sum_apply, smul_mul_smul_comm,
    map_smul, smul_apply, smul_eq_mul] at values
  exact values.symm

theorem repr_sum_smul (c : Fin (N + 1) → R) (m : Fin (N + 1)) :
    e.repr (∑ k, c k • e k) m = c m := by
  rw [← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- The homomorphism sending the given basis to the standard vectors over the target. -/
def basedHom (he : e 0 = 1) {R₂ : Type*} [CommRing R₂] (T : Table R₂ N) (f : R →+* R₂)
    (hf : ∀ i j k, f (e.repr (e i * e j) k) = (_root_.TableAlgebra.Table.γ T) i j k) :
    C →+* TAlg T where
  toFun x := ⟨fun i => f (e.repr x i)⟩
  map_zero' := TAlg.ext T (funext fun k => by
    change f (e.repr 0 k) = 0
    rw [map_zero, zero_apply, map_zero])
  map_one' := TAlg.ext T (funext fun k => by
    change f (e.repr 1 k) = (Pi.single 0 (1 : R₂) : Fin (N + 1) → R₂) k
    rw [← he, e.repr_self, Finsupp.single_apply, Pi.single_apply]
    rw [apply_ite f]
    exact if_congr Iff.rfl (map_one f) (map_zero f))
  map_add' x y := TAlg.ext T (funext fun k => by
    change f (e.repr (x + y) k) = f (e.repr x k) + f (e.repr y k)
    rw [map_add, add_apply, map_add])
  map_mul' x y := TAlg.ext T (funext fun k => by
    change f (e.repr (x * y) k) =
      cst (Table.γ T) (fun j => f (e.repr x j)) (fun j => f (e.repr y j)) k
    rw [repr_mul_eq_cst, cst_map, show (fun i j k => f (e.repr (e i * e j) k)) =
      (Table.γ T) from funext fun i => funext fun j => funext (hf i j)])

@[scoped simp] theorem basedHom_coord (he : e 0 = 1) {R₂ : Type*} [CommRing R₂] (T : Table R₂ N)
    (f : R →+* R₂) (hf : ∀ i j k, f (e.repr (e i * e j) k) =
      (_root_.TableAlgebra.Table.γ T) i j k) (x : C) (k : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (basedHom e he T f hf x)) k = f (e.repr x k) := rfl

/-- The induced homomorphism is surjective whenever the coefficient map is. -/
private theorem onto (he : e 0 = 1) {R₂ : Type*} [CommRing R₂] (T : Table R₂ N)
    (f : R →+* R₂) (hf : ∀ i j k, f (e.repr (e i * e j) k) = (Table.γ T) i j k)
    (surj : Function.Surjective f) : Function.Surjective (basedHom e he T f hf) := by
  intro x
  choose a ha using fun i => surj ((TAlg.coord x) i)
  refine ⟨∑ i, a i • e i, TAlg.ext T (funext fun k => ?_)⟩
  rw [basedHom_coord, repr_sum_smul, ha]

private theorem overScalars (he : e 0 = 1) {R₂ : Type*} [CommRing R₂] (T : Table R₂ N)
    (f : R →+* R₂) (hf : ∀ i j k, f (e.repr (e i * e j) k) = (Table.γ T) i j k) (r : R) :
    basedHom e he T f hf (algebraMap R C r) = algebraMap R₂ (TAlg T) (f r) := by
  apply TAlg.ext
  funext k
  rw [basedHom_coord, Algebra.algebraMap_eq_smul_one, ← he, map_smul, e.repr_self,
    smul_apply, smul_eq_mul, Finsupp.single_apply, TAlg.algebraMap_coord,
    Pi.single_apply, map_mul]
  rw [apply_ite f, map_one, map_zero, mul_ite, mul_one, mul_zero]

private theorem onEvaluation (he : e 0 = 1) {R₂ : Type*} [CommRing R₂] (T : Table R₂ N)
    (f : R →+* R₂) (hf : ∀ i j k, f (e.repr (e i * e j) k) = (Table.γ T) i j k)
    (x : C) (q : R[X]) : basedHom e he T f hf (aeval x q) =
      aeval (basedHom e he T f hf x) (q.map f) := by
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map]
  exact congrArg (fun g => q.eval₂ g (basedHom e he T f hf x))
    (RingHom.ext (overScalars e he T f hf))

/-- Change the coefficients of a table algebra using its distinguished basis. -/
def TAlg.mapHom (T₁ : Table R N) {R₂ : Type*} [CommRing R₂] (T₂ : Table R₂ N) (f : R →+* R₂)
    (hf : ∀ i j k, f ((_root_.TableAlgebra.Table.γ T₁) i j k) =
      (_root_.TableAlgebra.Table.γ T₂) i j k) : TAlg T₁ →+* TAlg T₂ :=
  (basedHom (TAlg.basis T₁) (TAlg.basis_zero T₁) T₂ f fun i j k =>
    (congrArg f (TAlg.repr_basis_mul_basis T₁ i j k)).trans (hf i j k)).copy
      (fun x => ⟨fun k => f ((TAlg.coord x) k)⟩) (funext fun x => TAlg.ext T₂
        (funext fun k => congrArg f (TAlg.basis_repr_apply T₁ x k).symm))

@[scoped simp] theorem TAlg.mapHom_coord (T₁ : Table R N) {R₂ : Type*} [CommRing R₂] (T₂ : Table R₂
  N)
    (f : R →+* R₂) (hf : ∀ i j k, f ((_root_.TableAlgebra.Table.γ T₁) i j k) =
      (_root_.TableAlgebra.Table.γ T₂) i j k) (x : TAlg T₁) (k : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (TAlg.mapHom T₁ T₂ f hf x)) k =
      f ((_root_.TableAlgebra.TAlg.coord x) k) := rfl

end Homs

section PolyKer

variable {S T : Type*} [CommRing S] [CommRing T]

/-- A section of multiplication by the generator on its image, preserving zero. -/
def divε (ε c : S) : S := by
  classical
  exact if h : c ≠ 0 ∧ ε ∣ c then h.2.choose else 0

theorem divε_zero (ε : S) : divε ε 0 = 0 := by
  rw [divε, dite_eq_right (fun h => h.1 rfl)]

theorem mul_divε (ε c : S) (h : ε ∣ c) : ε * divε ε c = c := by
  rcases eq_or_ne c 0 with rfl | ne
  · rw [divε_zero, mul_zero]
  · rw [divε, dite_eq_left (And.intro ne h)]
    exact h.choose_spec.symm

theorem exists_eq_C_mul_of_map_eq_zero (π : S →+* T) (ε : S) (hker : ∀ a : S, π a = 0 ↔ ε ∣ a)
    (f : S[X]) (hf : f.map π = 0) : ∃ g : S[X], f = C ε * g := by
  refine (Polynomial.C_dvd_iff_dvd_coeff ε f).mpr fun i => (hker _).mp ?_
  rw [← coeff_map, hf, coeff_zero]

end PolyKer

open AlgebraicCurves.Geometry.Proofs.Exists_bounded_two_cochain_of_local_coboundaries.PatchSol
  (D2_smul)
open AlgebraicCurves.Geometry.Proofs.Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol
  (D2 pairSum D2_map)

section Variation

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The associativity defect of a table. -/
private def defect (f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → R) (i j l m : Fin (n + 1)) :=
  (∑ k, f i j k * f k l m) - ∑ k, f j l k * f i k m

-- The linear term of the defect is the negative of the Hochschild differential.
private theorem variation (T : Table R n) (e a : R)
    (f g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → R)
    (correction : ∀ i j k, (Table.γ T) i j k = f i j k + e * g i j k)
    (i j l m : Fin (n + 1)) (h : defect f i j l m = e * a) :
    e * (a - D2 f g i j l m + e * defect g i j l m) = 0 := by
  have expand (x y z w : R) :
      (x + e * y) * (z + e * w) = x * z + e * (x * w + y * z) + e * (e * (y * w)) := by ring
  have assoc := Table.assoc T i j l m
  simp only [correction, expand, Finset.sum_add_distrib, ← Finset.mul_sum] at assoc
  unfold defect at h
  unfold D2 pairSum defect
  linear_combination assoc - h

-- Localization preserves the condition that the annihilator dies under reduction.
private theorem annihilator {S U : Type*} [CommRing S] [CommRing U] (M : Submonoid R)
    [Algebra R S] [IsLocalization M S] (f : S →+* U) (e : R)
    (h : ∀ x : R, e * x = 0 → f (algebraMap R S x) = 0)
    (y : S) (hy : algebraMap R S e * y = 0) : f y = 0 := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M y
  have vanishes : algebraMap R S (e * a) = 0 := by
    rw [map_mul, ← hs, ← mul_assoc, hy, zero_mul]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M S _).mp vanishes
  have kill : e * ((t : R) * a) = 0 := by rw [mul_left_comm, ht]
  have value := h _ kill
  rw [map_mul, ← hs, map_mul, map_mul] at value
  exact ((IsLocalization.map_units S s).map f).mul_left_eq_zero.mp
    (((IsLocalization.map_units S t).map f).mul_right_eq_zero.mp value)

end Variation


section Lift

variable {n : ℕ} {R S k : Type*} [CommRing R] [CommRing S] [CommRing k]
  [Nontrivial k] [IsLocalRing S] {B : Type*} [CommRing B] [Algebra R B]

private theorem transferGenerator (b : Module.Basis (Fin (n + 1)) R B) (hb : b 0 = 1)
    (P : Ideal R) (T : Table S n) (U : Table k n) (p : R →+* k) (q : S →+* k)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (kill : ∀ x ∈ P, p x = 0)
    (left : ∀ i j m, p (b.repr (b i * b j) m) = (Table.γ U) i j m)
    (right : ∀ i j m, q ((Table.γ T) i j m) = (Table.γ U) i j m)
    (generator : ∃ y : B, ∀ z : B, ∃ f : R[X], z - aeval y f ∈ P • (⊤ : Submodule R B)) :
    ∃ y : TAlg T, ∀ z : TAlg T, ∃ f : S[X], z - aeval y f ∈
      IsLocalRing.maximalIdeal S • (⊤ : Submodule S (TAlg T)) := by
  let e := TAlg.basis T
  have unit : e 0 = 1 := TAlg.basis_zero T
  have products (i j m) : q (e.repr (e i * e j) m) = (Table.γ U) i j m :=
    (congrArg q (TAlg.repr_basis_mul_basis T i j m)).trans (right i j m)
  let r := basedHom b hb U p left
  let t := basedHom e unit U q products
  have reduces (z : B) (hz : z ∈ P • (⊤ : Submodule R B)) : r z = 0 := by
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro c hc w _
      rw [Algebra.smul_def, map_mul, overScalars, kill c hc, map_zero, zero_mul]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  obtain ⟨x, gen⟩ := generator
  obtain ⟨y, hy⟩ := onto e unit U q products hq (r x)
  refine ⟨y, fun z => ?_⟩
  obtain ⟨w, hw⟩ := onto b hb U p left hp (t z)
  obtain ⟨f, hf⟩ := gen w
  obtain ⟨g, hg⟩ := Polynomial.map_surjective q hq (f.map p)
  have reduced : t (z - aeval y g) = 0 := by
    have hx := reduces _ hf
    rw [map_sub, onEvaluation, hw] at hx
    rw [map_sub, onEvaluation, hy, hg]
    exact hx
  refine ⟨g, ?_⟩
  let v := z - aeval y g
  have vanish (i) : q (e.repr v i) = 0 :=
    (congrArg (fun a : TAlg U => (TAlg.coord a) i) reduced).trans rfl
  change v ∈ _
  rw [← e.sum_repr v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  exact (IsLocalRing.mem_maximalIdeal _).mpr fun u => (u.map q).ne_zero (vanish i)

private theorem liftTable [IsLocalRing R] (π : R →+* S) (surj : Function.Surjective π)
    (T : Table S n)
    (gen : ∃ y : TAlg T, ∀ z : TAlg T, ∃ f : S[X], z - aeval y f ∈
      IsLocalRing.maximalIdeal S • (⊤ : Submodule S (TAlg T))) :
    ∃ U : Table R n, ∀ i j m, π ((Table.γ U) i j m) = (Table.γ T) i j m := by
  obtain ⟨C, ringC, algC, e, σ, unit, commutes, basis⟩ :=
    Algebra.exists_lift_basis_of_surjective_of_monogenic_specialFibre R S π surj
      (TAlg T) _ (TAlg.basis T) 0 (TAlg.basis_zero T) gen
  have scale (a : R) (v : C) : σ (a • v) = π a • σ v := by
    simp only [Algebra.smul_def, map_mul, commutes]
  refine ⟨tableOfBasis e unit, fun i j m => ?_⟩
  have comparison := congrArg σ (e.sum_repr (e i * e j))
  rw [map_sum, map_mul σ, basis, basis] at comparison
  simp only [scale, basis] at comparison
  have entry := congrArg (fun v => (TAlg.basis T).repr v m) comparison
  simpa only [repr_sum_smul, TAlg.repr_basis_mul_basis, tableOfBasis_γ] using entry

end Lift

section Denominators

variable {K : Type*} [Field K] {n : ℕ}

private theorem clearCorrection (P : Ideal K[X]) [P.IsPrime]
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Localization.AtPrime P)
    (unit : ∀ j k, g 0 j k = 0) (symm : ∀ i j k, g i j k = g j i k)
    (eq : ∀ i j l m, D2 (fun i j k => algebraMap K[X] (Localization.AtPrime P) (γ i j k))
      g i j l m = algebraMap K[X] (Localization.AtPrime P) (a i j l m)) :
    ∃ s : K[X], s ∉ P ∧ ∃ f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, f 0 j k = 0) ∧ (∀ i j k, f i j k = f j i k) ∧
      ∀ i j l m, D2 γ f i j l m = s * a i j l m := by
  let ι := algebraMap K[X] (Localization.AtPrime P)
  have inject : Function.Injective ι := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl
    (fun t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) => g t.1 t.2.1 t.2.2)
  choose vals hvals using fun t => hs t
  let f i j k := vals (i, j, k)
  have image (i j k) : ι (f i j k) = ι s * g i j k :=
    (hvals (i,j,k)).trans (Algebra.smul_def (s : K[X]) _)
  refine ⟨s, s.property, f, fun j k => inject ?_, fun i j k => inject ?_,
    fun i j l m => inject ?_⟩
  · rw [image, unit, mul_zero, map_zero]
  · rw [image, image, symm i j k]
  · have coord : (fun i j k => ι (f i j k)) = ι s • g :=
      funext fun i => funext fun j => funext (image i j)
    rw [D2_map, coord, D2_smul, eq, map_mul]

end Denominators

section Main

variable {K : Type u} [Field K] {n : ℕ} {B : Type v} [CommRing B] [Algebra K[X] B]

theorem main
    (b : Module.Basis (Fin (n + 1)) K[X] B) (hb0 : b 0 = 1)
    (A' : Type w) [CommRing A'] (A : Type w') [CommRing A]
    (π : A' →+* A) (hπ : Function.Surjective π) (ε : A') (hker : ∀ a : A', π a = 0 ↔ ε ∣ a)
    (ρ : A →+* K) (hρ : Function.Surjective ρ)
    (hann : ∀ a : A', ε * a = 0 → ρ (π a) = 0)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγB : ∀ i j k, (γ i j k).map ρ = b.repr (b i * b j) k)
    (γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hγ'1 : ∀ j k, γ' 0 j k = if j = k then 1 else 0)
    (hγ'c : ∀ i j k, γ' i j k = γ' j i k)
    (hγ'π : ∀ i j k, (γ' i j k).map π = γ i j k)
    (ac : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hac : ∀ i j l m, (∑ k, γ' i j k * γ' k l m) - (∑ k, γ' j l k * γ' i k m) =
      Polynomial.C ε * ac i j l m)
    (P : Ideal K[X]) (hP : P.IsMaximal)
    (hmono : ∃ y : B, ∀ z : B, ∃ q : Polynomial K[X],
      z - aeval y q ∈ P • (⊤ : Submodule K[X] B)) :
    ∃ s : K[X], s ∉ P ∧ ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
      ∀ i j l m, (∑ k, φ j l k * b.repr (b i * b k) m) - (∑ k, b.repr (b i * b j) k * φ k l m) +
          (∑ k, b.repr (b j * b l) k * φ i k m) - (∑ k, φ i j k * b.repr (b k * b l) m) =
        s * (ac i j l m).map (ρ.comp π) := by
  classical
  have pm : P.IsMaximal := hP
  let p := Polynomial.mapRingHom π
  let r := Polynomial.mapRingHom ρ
  have ps : Function.Surjective p := Polynomial.map_surjective π hπ
  have rs : Function.Surjective r := Polynomial.map_surjective ρ hρ
  let Q := P.comap r
  have qm : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective r rs
  have qp : Q.IsPrime := qm.isPrime
  let J := Q.comap p
  have jm : J.IsMaximal := Ideal.comap_isMaximal_of_surjective p ps
  have jp : J.IsPrime := jm.isPrime
  let S := Localization.AtPrime Q
  let R := Localization.AtPrime J
  let L := Localization.AtPrime P
  let iS := algebraMap A[X] S
  let iR := algebraMap A'[X] R
  let iL := algebraMap K[X] L
  let proj : R →+* S := Localization.localRingHom J Q p rfl
  let reduce : R →+* L := Localization.localRingHom J P (r.comp p) rfl
  have project (x) : proj (iR x) = iS (p x) := Localization.localRingHom_to_map J Q p rfl x
  have eval (x) : reduce (iR x) = iL (r (p x)) :=
    Localization.localRingHom_to_map J P (r.comp p) rfl x
  have pe : p (C ε) = 0 := by
    change (C ε).map π = 0
    rw [map_C, (hker ε).mpr (dvd_refl ε), map_zero]
  have ker : RingHom.ker p = Ideal.span {C ε} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact ⟨exists_eq_C_mul_of_map_eq_zero π ε hker x, fun ⟨b, eq⟩ => by
      rw [eq, map_mul, pe, zero_mul]⟩
  let e := iR (C ε)
  have projKer : RingHom.ker proj = Ideal.span {e} := by
    have mapped : RingHom.ker proj = (RingHom.ker p).map iR :=
      IsLocalization.ker_map S p (Q.map_primeCompl_comap_of_surjective p ps)
    rw [mapped, ker, Ideal.map_span, Set.image_singleton]
  have re : reduce e = 0 := by rw [show e = iR (C ε) from rfl, eval, pe, map_zero, map_zero]
  have kill : ∀ x : R, e * x = 0 → reduce x = 0 := by
    apply annihilator J.primeCompl reduce (C ε)
    intro x hx
    rw [eval, show r (p x) = 0 from ?_, map_zero]
    change (x.map π).map ρ = 0
    apply AddMonoidAlgebra.ext
    ext i
    rw [coeff_map, coeff_map, coeff_zero]
    apply hann
    simpa only [coeff_C_mul, coeff_zero] using congrArg (fun f : A'[X] => f.coeff i) hx
  -- Both frames reduce to one multiplication table over the residue field.
  let k := K[X] ⧸ P
  let : Field k := Ideal.Quotient.field P
  let mk : K[X] →+* k := Ideal.Quotient.mk P
  have units (s : Q.primeCompl) : IsUnit ((mk.comp r) s) :=
    isUnit_iff_ne_zero.mpr fun h => s.property ((Ideal.Quotient.eq_zero_iff_mem (I := P)).mp h)
  let q : S →+* k := IsLocalization.lift (M := Q.primeCompl) (S := S) units
  have commutes (x) : q (iS x) = mk (r x) := IsLocalization.lift_eq units x
  have qs : Function.Surjective q := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, rfl⟩ := rs z
    exact ⟨iS w, commutes w⟩
  let T := Table.map (⟨γ, hγ1, hγc, hγa⟩ : Table A[X] n) iS
  let U := Table.map (tableOfBasis b hb0) mk
  have right (i j m) : q ((Table.γ T) i j m) = (Table.γ U) i j m :=
    (commutes (γ i j m)).trans (congrArg mk (hγB i j m))
  have mono := transferGenerator b hb0 P T U mk q Ideal.Quotient.mk_surjective qs
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h) (fun _ _ _ => rfl) right hmono
  have ontoProj : Function.Surjective proj := by
    have : IsLocalization (J.primeCompl.map p) S := by
      rw [show J.primeCompl.map p = Q.primeCompl from Q.map_primeCompl_comap_of_surjective p ps]
      infer_instance
    exact IsLocalization.map_surjective_of_surjective J.primeCompl R S ps
  obtain ⟨V, hv⟩ := liftTable proj ontoProj T mono
  -- Any choices of quotients work. Their residues are forced by the annihilator.
  let f i j k := iR (γ' i j k)
  have divides (i j k) : e ∣ (Table.γ V) i j k - f i j k := by
    rw [← Ideal.mem_span_singleton, ← projKer, RingHom.mem_ker, map_sub, hv, sub_eq_zero]
    exact ((project (γ' i j k)).trans (congrArg iS (hγ'π i j k))).symm
  choose g hg using fun i j k => show ∃ z, (Table.γ V) i j k - f i j k = e * z from divides i j k
  let δ i j k := reduce (g i j k)
  have normalized (j k) : δ 0 j k = 0 := by
    apply kill
    rw [← hg, Table.unit V]
    change _ - iR (γ' 0 j k) = 0
    rw [hγ'1]
    split <;> simp only [map_one, map_zero, sub_self]
  have symmetric (i j k) : δ i j k = δ j i k := by
    change reduce (g i j k) = reduce (g j i k)
    rw [← sub_eq_zero, ← map_sub]
    apply kill
    rw [mul_sub, ← hg, ← hg, Table.comm V i j k,
      show f i j k = f j i k from congrArg iR (hγ'c i j k),
      sub_self]
  have reduced (i j k) : reduce (f i j k) = iL (b.repr (b i * b j) k) :=
    (eval (γ' i j k)).trans (congrArg iL ((congrArg r (hγ'π i j k)).trans (hγB i j k)))
  have assoc (i j l m) : defect f i j l m = e * iR (ac i j l m) := by
    simpa only [defect, f, e, map_sub, map_sum, map_mul] using congrArg iR (hac i j l m)
  have adjust (i j k) : (Table.γ V) i j k = f i j k + e * g i j k :=
    (sub_eq_iff_eq_add.mp (hg i j k)).trans (add_comm _ _)
  refine clearCorrection P (fun i j k => b.repr (b i * b j) k)
    (fun i j l m => (ac i j l m).map (ρ.comp π)) δ normalized symmetric ?_
  intro i j l m
  have eq := kill _ (variation V e _ f g adjust i j l m (assoc i j l m))
  rw [map_add, map_sub, map_mul, re, zero_mul, add_zero, sub_eq_zero, D2_map, eval] at eq
  have reduceTable : (fun i j k => reduce (f i j k)) =
      fun i j k => iL (b.repr (b i * b j) k) :=
    funext fun i => funext fun j => funext (reduced i j)
  rw [reduceTable] at eq
  change D2 (fun i j k => iL (b.repr (b i * b j) k)) δ i j l m = iL ((ac i j l m).map (ρ.comp π))
  rw [← eq]
  change iL (((ac i j l m).map π).map ρ) = _
  rw [Polynomial.map_map]

end Main

end LocCobSol

end

theorem _root_.AlgebraicCurve.exists_local_coboundary_of_smallExtension_of_monogenic_fibre
    (K : Type u) [Field K] (n : ℕ) (B : Type v) [CommRing B] [Algebra K[X] B]
    (b : Module.Basis (Fin (n + 1)) K[X] B) (hb0 : b 0 = 1)
    (A' : Type w) [CommRing A'] (A : Type w') [CommRing A]
    (π : A' →+* A) (hπ : Function.Surjective π) (ε : A') (hker : ∀ a : A', π a = 0 ↔ ε ∣ a)
    (ρ : A →+* K) (hρ : Function.Surjective ρ)
    (hann : ∀ a : A', ε * a = 0 → ρ (π a) = 0)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγB : ∀ i j k, (γ i j k).map ρ = b.repr (b i * b j) k)
    (γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hγ'1 : ∀ j k, γ' 0 j k = if j = k then 1 else 0)
    (hγ'c : ∀ i j k, γ' i j k = γ' j i k)
    (hγ'π : ∀ i j k, (γ' i j k).map π = γ i j k)
    (ac : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hac : ∀ i j l m, (∑ k, γ' i j k * γ' k l m) - (∑ k, γ' j l k * γ' i k m) =
      Polynomial.C ε * ac i j l m)
    (P : Ideal K[X]) (hP : P.IsMaximal)
    (hmono : ∃ y : B, ∀ z : B, ∃ q : Polynomial K[X],
      z - aeval y q ∈ P • (⊤ : Submodule K[X] B)) :
    ∃ s : K[X], s ∉ P ∧ ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
      ∀ i j l m, (∑ k, φ j l k * b.repr (b i * b k) m) - (∑ k, b.repr (b i * b j) k * φ k l m) +
          (∑ k, b.repr (b j * b l) k * φ i k m) - (∑ k, φ i j k * b.repr (b k * b l) m) =
        s * (ac i j l m).map (ρ.comp π) :=
  LocCobSol.main b hb0 A' A π hπ ε hker ρ hρ hann γ hγ1 hγc hγa hγB γ' hγ'1 hγ'c hγ'π ac hac P hP
    hmono
end AlgebraicCurves.Geometry.Proofs.Exists_local_coboundary_of_smallExtension_of_monogenic_fibre
end ProofImplementation
