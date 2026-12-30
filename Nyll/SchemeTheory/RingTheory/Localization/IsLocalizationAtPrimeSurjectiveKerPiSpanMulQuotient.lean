/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.Tactic.Choose
import Mathlib.RingTheory.FractionalIdeal.Operations
import StacksFrontier.RingTheory.EssentialFiniteness.ArtinianTarget

/-!
# Local quotients of a finite birational extension

The image of the finite algebra generates each local quotient, and
a power of the corresponding maximal ideal kills it. Present the
algebra once by a finite free module. Interpolating its coordinates
by the Chinese remainder theorem gives all prescribed classes at once.
-/

@[expose] public section

noncomputable section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsLocalizationAtPrimeSurjective

universe u

open scoped Pointwise

namespace FinQuotLG

section Loc

variable {A : Type u} [CommRing A] [IsDomain A] {K : Type u} [Field K] [Algebra A K]
  [IsFractionRing A K]
  (R : Type u) [CommRing R] [Algebra R K] [Algebra A R] [IsScalarTower A R K]
  (m : Ideal A) [m.IsMaximal] [IsLocalization.AtPrime R m]

theorem mem_range_iff (x : K) :
    x ∈ Set.range (algebraMap R K) ↔ ∃ (a s : A) (_ : s ∉ m), x = algebraMap A K a * (algebraMap A K
      s)⁻¹ := by
  let j := Localization.mapToFractionRing K m.primeCompl R m.primeCompl_le_nonZeroDivisors
  have hj : algebraMap R K = j.toRingHom := by
    apply IsLocalization.ringHom_ext m.primeCompl
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.ext fun a => (j.commutes a).symm
  rw [hj]
  exact Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField
    K m.primeCompl m.primeCompl_le_nonZeroDivisors R x

end Loc

section Sets

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  {K : Type u} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
  (m : Ideal A) [hm : m.IsMaximal] (B : Subalgebra A K)

omit hm [IsDomain A] in
theorem algebraMap_ne_zero {s : A} (hs : s ∉ m) : algebraMap A K s ≠ 0 := by
  intro e
  apply hs
  have h := IsFractionRing.injective A K (e.trans (map_zero _).symm)
  rw [h]
  exact m.zero_mem

/-- The usual local subalgebra, regarded as a vector space over the ground field. -/
def locSub : Submodule k K :=
  (Localization.subalgebra.ofField K m.primeCompl
    m.primeCompl_le_nonZeroDivisors).toSubmodule.restrictScalars k

theorem mem_locSub_iff (x : K) :
    x ∈ locSub k m ↔ ∃ (a s : A) (_ : s ∉ m), x = algebraMap A K a * (algebraMap A K s)⁻¹ := by
  rfl

/-- Extend the span of the finite algebra to the local subalgebra. -/
def locBSub : Submodule k K :=
  let S := Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors
  ((Submodule.span S (B : Set K)).restrictScalars A).restrictScalars k

theorem mem_locBSub_iff (x : K) :
    x ∈ locBSub k m B ↔ ∃ b : K, b ∈ B ∧ ∃ s : A, s ∉ m ∧ x = b * (algebraMap A K s)⁻¹ := by
  let S := Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors
  have convertFraction (s : m.primeCompl) (b : K) :
      IsLocalization.mk' S 1 s • b = b * (algebraMap A K (s : A))⁻¹ := by
    rw [Algebra.smul_def, eq_mul_inv_iff_mul_eq₀ (algebraMap_ne_zero m s.property),
      mul_right_comm, IsScalarTower.algebraMap_apply A S K (s : A), ← map_mul,
      IsLocalization.mk'_spec, map_one, map_one, one_mul]
  change x ∈ Submodule.span S (B : Set K) ↔ _
  rw [IsLocalization.mem_span_iff (M := m.primeCompl)]
  have span : Submodule.span A (B : Set K) = B.toSubmodule := Submodule.span_eq B.toSubmodule
  rw [span]
  constructor
  · rintro ⟨b, hb, s, rfl⟩
    exact ⟨b, hb, s, s.property, convertFraction s b⟩
  · rintro ⟨b, hb, s, hs, rfl⟩
    exact ⟨b, hb, ⟨s, hs⟩, (convertFraction ⟨s, hs⟩ b).symm⟩

theorem locSub_le_locBSub : locSub k m ≤ locBSub k m B := by
  intro x hx
  obtain ⟨a, s, hs, e⟩ := (mem_locSub_iff k m x).mp hx
  exact (mem_locBSub_iff k m B x).mpr ⟨_, B.algebraMap_mem a, s, hs, e⟩

theorem le_locBSub : (Submodule.span k (B : Set K)) ≤ locBSub k m B := by
  apply Submodule.span_le.mpr
  intro b hb
  exact Submodule.subset_span (R := ↥(Localization.subalgebra.ofField K m.primeCompl
    m.primeCompl_le_nonZeroDivisors)) (s := (B : Set K)) hb

variable (R : Type u) [CommRing R] [Algebra R K] [Algebra A R] [IsScalarTower A R K]
  [IsLocalization.AtPrime R m]

theorem span_range_eq_locSub : Submodule.span k (Set.range (algebraMap R K)) = locSub k m := by
  have setEq : Set.range (algebraMap R K) = (↑(locSub (K := K) k m) : Set K) := by
    ext x
    rw [mem_range_iff R m, SetLike.mem_coe, mem_locSub_iff]
  rw [setEq, Submodule.span_eq]

theorem span_mul_range_eq_locBSub :
    Submodule.span k ((B : Set K) * Set.range (algebraMap R K)) = locBSub k m B := by
  have setEq : (B : Set K) * Set.range (algebraMap R K) = (locBSub k m B : Set K) := by
    ext x
    rw [Set.mem_mul, SetLike.mem_coe, mem_locBSub_iff]
    constructor
    · rintro ⟨b, hb, u, hu, rfl⟩
      obtain ⟨a, s, hs, rfl⟩ := (mem_range_iff R m u).mp hu
      exact ⟨_, B.mul_mem hb (B.algebraMap_mem a), s, hs, (mul_assoc _ _ _).symm⟩
    · rintro ⟨b, hb, s, hs, rfl⟩
      refine ⟨b, hb, _, ?_, rfl⟩
      apply (mem_range_iff R m _).mpr
      exact ⟨1, s, hs, by rw [map_one, one_mul]⟩
  rw [setEq, Submodule.span_eq]

end Sets

section Denominator

variable {A : Type u} [CommRing A] [IsDomain A] {K : Type u} [Field K] [Algebra A K]
  [IsFractionRing A K]
  (B : Subalgebra A K)

theorem exists_denominator (hB : Module.Finite A B) :
    ∃ d : A, d ≠ 0 ∧ ∀ b : K, b ∈ B → ∃ a : A, algebraMap A K d * b = algebraMap A K a := by
  have fg : B.toSubmodule.FG := Module.Finite.iff_fg.mp hB
  obtain ⟨d, hd, h⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A) fg
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun b hb => ?_⟩
  obtain ⟨a, ha⟩ := h b hb
  exact ⟨a, (Algebra.smul_def d b).symm.trans ha.symm⟩

end Denominator

section Support

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

omit [IsDomain A] in
theorem finite_setOf_isMaximal_mem (hdim : ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → p.IsMaximal) {d : A}
  (hd : d ≠ 0) :
    {m : Ideal A | m.IsMaximal ∧ d ∈ m}.Finite := by
  let D := Ideal.span {d}
  have min (P : Ideal A) (hp : P.IsPrime) (hdp : D ≤ P) : P.IsMaximal := by
    apply hdim P hp
    intro e
    have mem := (Ideal.span_singleton_le_iff_mem _).mp hdp
    exact hd (Ideal.mem_bot.mp (e ▸ mem))
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing A D).subset ?_
  intro M h
  have le : D ≤ M := (Ideal.span_singleton_le_iff_mem M).mpr h.2
  exact ⟨⟨h.1.isPrime, le⟩, fun P hp sub =>
    ((min P hp.1 hp.2).eq_of_le h.1.ne_top sub).ge⟩

omit [IsDomain A] in
theorem exists_pow_forall_mul_mem (hdim : ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → p.IsMaximal)
    (m : Ideal A) [hm : m.IsMaximal] {d : A} (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ x ∈ m ^ N, ∃ a s : A, s ∉ m ∧ s * x = d * a := by
  classical
  let points := (finite_setOf_isMaximal_mem hdim hd).toFinset.erase m
  let L := ∏ P ∈ points, P
  have miss : ¬ L ≤ m := by
    intro le
    obtain ⟨P, hP, hle⟩ := hm.isPrime.prod_le.mp le
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hP
    have maxP : P.IsMaximal := ((finite_setOf_isMaximal_mem hdim hd).mem_toFinset.mp mem).1
    exact ne (maxP.eq_of_le hm.ne_top hle)
  have bound : L * m ≤ (Ideal.span {d}).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro P ⟨le, hp⟩
    by_cases e : P = m
    · subst P
      exact Ideal.mul_le_right
    have mem := (Ideal.span_singleton_le_iff_mem P).mp le
    have ne : P ≠ ⊥ := fun h => hd (Ideal.mem_bot.mp (h ▸ mem))
    have hP : P ∈ points := Finset.mem_erase.mpr
      ⟨e, (finite_setOf_isMaximal_mem hdim hd).mem_toFinset.mpr ⟨hdim P hp ne, mem⟩⟩
    exact Ideal.mul_le_left.trans (Ideal.prod_le_inf.trans (Finset.inf_le hP))
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg bound (IsNoetherian.noetherian _)
  rw [mul_pow] at hN
  obtain ⟨s, hs, out⟩ := not_le_iff_exists_mem_notMem.mp miss
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨a, e⟩ := Ideal.mem_span_singleton.mp
    (hN (Ideal.mul_mem_mul (Ideal.pow_mem_pow hs N) hx))
  exact ⟨a, s ^ N, fun h => out (hm.isPrime.mem_of_pow_mem N h), e⟩

end Support

section KeyEstimate

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  {K : Type u} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
  (m : Ideal A) [hm : m.IsMaximal] (B : Subalgebra A K)

include hm in
theorem mul_mem_locSub_of {d : A} (hdB : ∀ b : K, b ∈ B → ∃ a : A, algebraMap A K d * b =
  algebraMap A K a)
    {N : ℕ} (hN : ∀ x ∈ m ^ N, ∃ a s : A, s ∉ m ∧ s * x = d * a)
    {x : A} (hx : x ∈ m ^ N) {b : K} (hb : b ∈ B) :
    algebraMap A K x * b ∈ locSub k m (K := K) := by
  obtain ⟨a, s, hs, h⟩ := hN x hx
  obtain ⟨c, hc⟩ := hdB b hb
  apply (mem_locSub_iff k m _).mpr
  refine ⟨c * a, s, hs, ?_⟩
  rw [eq_mul_inv_iff_mul_eq₀ (algebraMap_ne_zero m hs), mul_right_comm, ← map_mul,
    mul_comm x s, h, map_mul, mul_right_comm, hc, map_mul]

end KeyEstimate

open Ideal

theorem exists_algebraMap_add_mem {k A : Type u} [Field k] [CommRing A] [Algebra k A] (m : Ideal A)
    (hres : Function.Surjective (algebraMap k (A ⧸ m))) (a : A) :
    ∃ (c : k) (n : A), n ∈ m ∧ a = algebraMap k A c + n := by
  obtain ⟨c, eq⟩ := hres (Ideal.Quotient.mk m a)
  change Ideal.Quotient.mk m (algebraMap k A c) = _ at eq
  exact ⟨c, _, Ideal.Quotient.eq.mp eq.symm, (add_sub_cancel _ _).symm⟩

theorem finite_quotient_pow (k A : Type u) [Field k] [CommRing A] [IsNoetherianRing A] [Algebra k A]
    (m : Ideal A) [m.IsMaximal] (hres : Function.Surjective (algebraMap k (A ⧸ m))) (N : ℕ) :
    Module.Finite k (A ⧸ m ^ N) := by
  by_cases h : N = 0
  · subst N
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.Finite.of_surjective (Algebra.linearMap k (A ⧸ (⊤ : Ideal A)))
      fun _ => ⟨0, Subsingleton.elim _ _⟩
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let D := A ⧸ m ^ N
  let r : D →+* A ⧸ m := Ideal.Quotient.factor (Ideal.pow_le_self h)
  have onto : Function.Surjective r := Ideal.Quotient.factor_surjective _
  have maximal := RingHom.ker_isMaximal_of_surjective r onto
  have : IsLocalRing D := by
    refine IsLocalRing.of_unique_max_ideal ⟨RingHom.ker r, maximal, fun J hJ => ?_⟩
    apply hJ.eq_of_le maximal.ne_top
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk m a = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra ha
    exact hJ.ne_top (J.eq_top_of_isUnit_mem hx
      (Ideal.Quotient.isUnit_mk_pow_of_notMem m (n := N) ha))
  have ker : RingHom.ker r = IsLocalRing.maximalIdeal D :=
    IsLocalRing.ker_eq_maximalIdeal r onto
  have : IsArtinianRing D := by
    apply (isArtinianRing_iff_isNilpotent_maximalIdeal D).mpr
    refine ⟨N, ?_⟩
    rw [← ker]
    change (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self h : m ^ N ≤ m))) ^ N = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  apply RingHom.finite_algebraMap.mp
  apply (finite_iff_residue_finite (algebraMap k D)).mpr
  apply RingHom.Finite.of_surjective
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := hres (r x)
  refine ⟨a, ?_⟩
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal D) (algebraMap k D a) =
    Ideal.Quotient.mk _ x
  rw [Ideal.Quotient.eq, ← ker, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact ha

theorem finite_of_surjective_of_smul_pow_le {k A : Type u} [Field k] [CommRing A]
  [IsNoetherianRing A] [Algebra k A]
    (m : Ideal A) [m.IsMaximal] (hres : Function.Surjective (algebraMap k (A ⧸ m))) (N : ℕ)
    {V : Type u} [AddCommGroup V] [Module k V] {ι : Type u} [Finite ι]
    (f : (ι → A) →ₗ[k] V) (hf : Function.Surjective f)
    (hker : ∀ g : ι → A, (∀ i, g i ∈ m ^ N) → f g = 0) :
    Module.Finite k V := by
  have : Module.Finite k (A ⧸ m ^ N) := finite_quotient_pow k A m hres N
  let red := (Ideal.Quotient.mkₐ k (m ^ N)).toLinearMap.compLeft ι
  have onto : Function.Surjective red := by
    intro x
    choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨a, funext ha⟩
  have bound : LinearMap.ker red ≤ LinearMap.ker f := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    apply hker
    exact fun i => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp ha) i)
  apply Module.Finite.of_surjective (red.liftOfSurjective onto ⟨f, bound⟩)
  intro x
  obtain ⟨a, rfl⟩ := hf x
  exact ⟨red a, LinearMap.equivOfSurjective_apply onto bound⟩

section Aux2

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  {K : Type u} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
  (m : Ideal A) [hm : m.IsMaximal]

theorem mul_inv_mem_locSub {x : K} (hx : x ∈ locSub k m (K := K)) {s : A} (hs : s ∉ m) :
    x * (algebraMap A K s)⁻¹ ∈ locSub k m (K := K) := by
  let S := Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors
  have inv : (algebraMap A K s)⁻¹ ∈ S :=
    ⟨1, s, hs, by rw [map_one, one_mul]⟩
  exact S.mul_mem hx inv

omit [IsDomain A] in
theorem exists_mul_sub_one_mem_pow {s : A} (hs : s ∉ m) (N : ℕ) : ∃ t : A, t * s - 1 ∈ m ^ N := by
  obtain ⟨x, hx⟩ := (Ideal.Quotient.isUnit_mk_pow_of_notMem m (n := N) hs).exists_right_inv
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨t, Ideal.Quotient.eq.mp ?_⟩
  rw [mul_comm, map_mul, ht, hx, map_one]

end Aux2

/-- Independent residue classes for a family of additive maps can be
interpolated one coefficient at a time. -/
private theorem interpolate {A : Type u} [CommRing A] {Z ι : Type u}
    (m : Z → Ideal A) [∀ z, (m z).IsMaximal] (inj : Function.Injective m) (N : Z → ℕ)
    (V : Z → Type u) [∀ z, AddCommGroup (V z)]
    (f : ∀ z, (ι → A) →+ V z) (onto : ∀ z, Function.Surjective (f z))
    (ann : ∀ z (x : ι → A), (∀ i, x i ∈ m z ^ N z) → f z x = 0)
    (support : {z | Nontrivial (V z)}.Finite) (v : ∀ z, V z) :
    ∃ x : ι → A, ∀ z, f z x = v z := by
  classical
  let T := {z | Nontrivial (V z)}
  let : Fintype T := support.fintype
  have coprime : Pairwise (Function.onFun IsCoprime fun z : T => m z.val ^ N z.val) := by
    intro z w ne
    apply IsCoprime.pow
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have maxZ : (m z.val).IsMaximal := inferInstance
    exact maxZ.coprime_of_ne inferInstance fun e => ne (Subtype.ext (inj e))
  choose pre hp using fun z => onto z (v z)
  choose x hx using fun i : ι =>
    Ideal.exists_forall_sub_mem_ideal coprime (fun z : T => pre z.val i)
  refine ⟨x, fun z => ?_⟩
  by_cases h : Nontrivial (V z)
  · rw [← hp z, ← sub_eq_zero, ← map_sub]
    exact ann z _ fun i => hx i ⟨z, h⟩
  · exact (not_nontrivial_iff_subsingleton.mp h).elim _ _

end FinQuotLG

open FinQuotLG in
theorem _root_.IsLocalization.AtPrime.surjective_and_ker_pi_span_mul_quotient_of_moduleFinite
    (k : Type u) [Field k] {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra k A]
    (K : Type u) [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    (hdim : ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → p.IsMaximal)
    (hres : ∀ m : Ideal A, m.IsMaximal → Function.Surjective (algebraMap k (A ⧸ m)))
    {X : Type u} (P : X → Prop) (R : X → Type u) [∀ z, CommRing (R z)] [∀ z, Algebra (R z) K]
    [∀ z : {z : X // P z}, Algebra A (R z.val)] [∀ z : {z : X // P z}, IsScalarTower A (R z.val) K]
    (𝔪 : {z : X // P z} → Ideal A) [∀ z, (𝔪 z).IsMaximal] (h𝔪 : Function.Injective 𝔪)
    [∀ z : {z : X // P z}, IsLocalization.AtPrime (R z.val) (𝔪 z)]
    (B : Subalgebra A K) (hB : Module.Finite A B) :
    let Bz : X → Submodule k K := fun z =>
      Submodule.span k ((B : Set K) * Set.range (algebraMap (R z) K))
    let Q : X → Type u := fun z =>
      ↥(Bz z) ⧸ (Submodule.span k (Set.range (algebraMap (R z) K))).comap (Bz z).subtype
    let φ : ↥(Submodule.span k (B : Set K)) →ₗ[k] ((z : {z : X // P z}) → Q z.val) :=
      LinearMap.pi fun z =>
        (Submodule.mkQ ((Submodule.span k (Set.range (algebraMap (R z.val) K))).comap
          (Bz z.val).subtype)).comp (Submodule.inclusion (Submodule.span_mono
        (fun b hb => Set.mem_mul.mpr ⟨b, hb, 1, ⟨1, map_one _⟩, mul_one b⟩)))
    Function.Surjective φ ∧
      LinearMap.ker φ = (⨅ z : {z : X // P z}, Submodule.span k (Set.range (algebraMap (R z.val)
        K))).comap
        (Submodule.span k (B : Set K)).subtype ∧
      {z : {z : X // P z} | Nontrivial (Q z.val)}.Finite ∧
      ∀ z : {z : X // P z}, FiniteDimensional k (Q z.val) := by
  intro Bz Q φ
  classical
  let Z := {z : X // P z}
  let W := Submodule.span k (B : Set K)
  let F := algebraMap A K
  have includeB (z : Z) : W ≤ Bz z.val :=
    Submodule.span_mono fun b hb => Set.mem_mul.mpr ⟨b, hb, 1, ⟨1, map_one _⟩, mul_one b⟩
  let proj (z : Z) : W →ₗ[k] Q z.val := (LinearMap.proj z).comp φ
  have project (z : Z) (b : W) :
      proj z b = Submodule.Quotient.mk (⟨b.val, includeB z b.property⟩ : Bz z.val) := rfl
  have zero (z : Z) (b : W) : proj z b = 0 ↔ b.val ∈ locSub k (𝔪 z) := by
    rw [project, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      span_range_eq_locSub k (𝔪 z) (R z.val)]
    rfl
  have fraction (z : Z) (x : Bz z.val) :
      ∃ b : K, b ∈ B ∧ ∃ s : A, s ∉ 𝔪 z ∧ x.val = b * (F s)⁻¹ := by
    apply (mem_locBSub_iff k (𝔪 z) B x.val).mp
    rw [← span_mul_range_eq_locBSub k (𝔪 z) B (R z.val)]
    exact x.property
  obtain ⟨d, nd, integral⟩ := exists_denominator B hB
  have support : {z : Z | Nontrivial (Q z.val)}.Finite := by
    refine ((finite_setOf_isMaximal_mem hdim nd).preimage h𝔪.injOn).subset ?_
    intro z hn
    refine ⟨inferInstance, ?_⟩
    by_contra h
    change Nontrivial (Q z.val) at hn
    obtain ⟨q, nq⟩ := exists_ne (0 : Q z.val)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    apply nq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      span_range_eq_locSub k (𝔪 z) (R z.val)]
    obtain ⟨b, hb, s, hs, eq⟩ := fraction z x
    obtain ⟨a, ha⟩ := integral b hb
    have localB : b ∈ locSub k (𝔪 z) := by
      apply (mem_locSub_iff k (𝔪 z) b).mpr
      exact ⟨a, d, h, (eq_mul_inv_iff_mul_eq₀ (algebraMap_ne_zero _ h)).mpr
        ((mul_comm _ _).trans ha)⟩
    change x.val ∈ locSub k (𝔪 z)
    rw [eq]
    exact mul_inv_mem_locSub k _ localB hs
  choose N hN using fun z : Z => exists_pow_forall_mul_mem hdim (𝔪 z) nd
  have annihilate (z : Z) (a : A) (ha : a ∈ 𝔪 z ^ N z) (b : B) :
      F a * b.val ∈ locSub k (𝔪 z) :=
    mul_mem_locSub_of k _ B integral (hN z) ha b.property
  obtain ⟨G, generate⟩ := hB.fg_top
  let v : G → B := fun i => i.val
  let L := Fintype.linearCombination A v
  have cover : Function.Surjective L := by
    apply (span_range_eq_top_iff_surjective_fintypeLinearCombination (R := A) (v := v)).mp
    rw [show Set.range v = (G : Set B) from Subtype.range_coe]
    exact generate
  let evaluate : (G → A) →ₗ[k] K := (B.val.toLinearMap.comp L).restrictScalars k
  let lift : (G → A) →ₗ[k] W := evaluate.codRestrict W fun a =>
    Submodule.subset_span (L a).property
  let f (z : Z) := (proj z).comp lift
  have onto (z : Z) : Function.Surjective (f z) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, hb, s, hs, eq⟩ := fraction z x
    obtain ⟨t, ht⟩ := exists_mul_sub_one_mem_pow (𝔪 z) hs (N z)
    obtain ⟨a, e⟩ := cover (t • (⟨b, hb⟩ : B))
    refine ⟨a, ?_⟩
    change proj z (lift a) = _
    rw [project, Submodule.Quotient.eq, Submodule.mem_comap,
      span_range_eq_locSub k (𝔪 z) (R z.val)]
    change (L a).val - x.val ∈ locSub k (𝔪 z)
    rw [e, eq]
    rw [Subalgebra.coe_smul, Algebra.smul_def]
    change F t * b - b * (F s)⁻¹ ∈ locSub k (𝔪 z)
    have diff : F t * b - b * (F s)⁻¹ = F (t * s - 1) * b * (F s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (show F s ≠ 0 from algebraMap_ne_zero _ hs), sub_mul,
        mul_assoc b, inv_mul_cancel₀ (show F s ≠ 0 from algebraMap_ne_zero _ hs),
        mul_one, map_sub, map_one, map_mul, sub_mul, one_mul, mul_right_comm]
    rw [diff]
    exact mul_inv_mem_locSub k _ (annihilate z _ ht ⟨b, hb⟩) hs
  have kills (z : Z) (a : G → A) (ha : ∀ i, a i ∈ 𝔪 z ^ N z) : f z a = 0 := by
    apply (zero z (lift a)).mpr
    change (Fintype.linearCombination A v a).val ∈ locSub k (𝔪 z)
    rw [Fintype.linearCombination_apply, AddSubmonoidClass.coe_finsetSum]
    apply Submodule.sum_mem
    intro i _
    rw [Subalgebra.coe_smul, Algebra.smul_def]
    exact annihilate z _ (ha i) (v i)
  refine ⟨?_, ?_, support, fun z =>
    finite_of_surjective_of_smul_pow_le (𝔪 z) (hres _ inferInstance) (N z)
      (f z) (onto z) (kills z)⟩
  · intro y
    obtain ⟨x, eq⟩ := interpolate 𝔪 h𝔪 N (fun z => Q z.val)
      (fun z => (f z).toAddMonoidHom) onto kills support y
    exact ⟨lift x, funext eq⟩
  · ext b
    rw [LinearMap.mem_ker, funext_iff, Submodule.mem_comap, Submodule.mem_iInf]
    apply forall_congr'
    intro z
    rw [span_range_eq_locSub k (𝔪 z) (R z.val)]
    exact zero z b

end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsLocalizationAtPrimeSurjective
end ProofImplementation
