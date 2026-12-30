/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.SplitIfs
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.GluedLines
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0GluedLinesSectionsEqOneSubsingletonH1
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0GluedLinesSections

/-! # Euler characteristic by simultaneous extension of both twists

Compare the two modules of sections at infinity with sufficiently
large bounds. Their quotient records two finite blocks of coefficients.
Interpolation below the original first bound corrects all node values
without changing either block. The dimension formula for nested
subspaces then gives both finiteness and the Euler characteristic.
-/

public noncomputable section

open LaurentPolynomial
open AlgebraicCurves.Cohomology.SubmoduleLayers
open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain

universe u
namespace TwoChartCech
namespace Nodes

variable {k : Type u} [Field k] {s : ℕ}

/-- Laurent polynomials satisfying the upper degree bound. -/
def upper (k : Type u) [Field k] (n : ℤ) : Submodule k k[T;T⁻¹] :=
  (invPolyPart k).toSubmodule.comap (LinearMap.mulRight k (T (-n)))

theorem upper_iff (f : k[T;T⁻¹]) (n : ℤ) :
    f ∈ upper k n ↔ ∀ j > n, f.coeff j = 0 := by
  change f * T (-n) ∈ invPolyPart k ↔ _
  rw [mul_T_mem_invPolyPart_iff]
  constructor
  · intro h j hj
    exact Finsupp.notMem_support_iff.mp fun m => by have := h j m; omega
  · intro h j hj
    have : ¬ n < j := fun lt => Finsupp.mem_support_iff.mp hj (h j lt)
    omega

theorem upper_mono {n m : ℤ} (h : n ≤ m) : upper k n ≤ upper k m :=
  fun f hf => (upper_iff f m).mpr fun j hj => (upper_iff f n).mp hf j (lt_of_le_of_lt h hj)

/-- Read a finite block of Laurent coefficients. -/
def block (k : Type u) [Field k] (n : ℤ) (r : ℕ) : k[T;T⁻¹] →ₗ[k] (Fin r → k) :=
  LinearMap.pi fun i =>
    { toFun := fun f => f.coeff (n + 1 + i.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem block_zero (n : ℤ) (r : ℕ) {f : k[T;T⁻¹]} (h : f ∈ upper k n) :
    block k n r f = 0 :=
  funext fun i => (upper_iff _ _).mp h (n + 1 + i.val) (by omega)

theorem below_block (n : ℤ) (r : ℕ) {f : k[T;T⁻¹]} (h : f ∈ upper k (n + r))
    (z : block k n r f = 0) : f ∈ upper k n := by
  apply (upper_iff _ _).mpr
  intro j hj
  rcases lt_or_ge (n + r) j with gt | le
  · exact (upper_iff _ _).mp h j gt
  let i : Fin r := ⟨(j - n - 1).toNat, by omega⟩
  have eq : n + 1 + i.val = j := by change n + 1 + ((j - n - 1).toNat : ℤ) = j; omega
  exact (congrArg f.coeff eq).symm.trans (congrFun z i)

theorem fill (n : ℤ) (r : ℕ) (u : Fin r → k) :
    ∃ f ∈ upper k (n + r), block k n r f = u := by
  let term (i : Fin r) : k[T;T⁻¹] := AddMonoidAlgebra.single (n + 1 + i.val) (u i)
  refine ⟨∑ i, term i, Submodule.sum_mem _ (fun i _ => ?_), ?_⟩
  · rw [upper_iff]
    intro j hj
    unfold term; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    omega
  · rw [map_sum]
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · change (term i).coeff (n + 1 + i.val) = _
      unfold term; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro j _ ne
      change (term j).coeff (n + 1 + i.val) = _
      unfold term; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro eq
      exact ne (Fin.ext (by omega))
    · exact fun h => (h (Finset.mem_univ i)).elim

variable (a b lam : Fin s → kˣ)

theorem correction (ha : Function.Injective a) (n : ℤ) (u : Fin s → k) :
    ∃ f ∈ upper k n, ∀ i, levalUnit k (a i) f = u i := by
  let d := n - ((s : ℤ) - 1)
  let c (i) := a i ^ d
  obtain ⟨p, hp⟩ := interpolate a ha (n := (s : ℤ) - 1) (by omega)
    (fun i => ((c i)⁻¹ : kˣ).val * u i)
  refine ⟨embed k _ p * T d, ?_, fun i => ?_⟩
  · change embed k _ p * T d * T (-n) ∈ invPolyPart k
    rw [mul_assoc, ← T_add, show d + -n = -((s : ℤ) - 1) by unfold d; omega]
    exact bound p
  · rw [map_mul, hp, levalUnit, LaurentPolynomial.eval₂_T]
    change ((c i)⁻¹).val * u i * (c i).val = _
    rw [mul_right_comm, Units.inv_mul, one_mul]

theorem blockEquiv (ha : Function.Injective a) (n m : ℤ) (r t : ℕ) :
    Nonempty (Layer (infinity a b lam n m) (infinity a b lam (n + r) (m + t)) ≃ₗ[k]
      (Fin r → k) × (Fin t → k)) := by
  let L := infinity a b lam n m
  let H := infinity a b lam (n + r) (m + t)
  let φ := ((block k n r).prodMap (block k m t)).comp H.subtype
  have kernel : LinearMap.ker φ = L.comap H.subtype := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change (block k n r z.val.1, block k m t z.val.2) = (0, 0) ↔
      GluedCond a b lam z.val ∧ z.val.1 ∈ upper k n ∧ z.val.2 ∈ upper k m
    exact ⟨fun h => ⟨z.property.1,
      below_block n r z.property.2.1 (congrArg Prod.fst h),
      below_block m t z.property.2.2 (congrArg Prod.snd h)⟩,
      fun h => Prod.ext (block_zero n r h.2.1) (block_zero m t h.2.2)⟩
  have onto : Function.Surjective φ := by
    rintro ⟨u, v⟩
    obtain ⟨f, hf, fu⟩ := fill n r u
    obtain ⟨g, hg, gv⟩ := fill m t v
    obtain ⟨p, hp, adjust⟩ := correction a ha n
      (fun i => levalUnit k (a i) f - (lam i : k) * levalUnit k (b i) g)
    have cond : GluedCond a b lam (f - p, g) := by
      intro i
      change levalUnit k (a i) (f - p) = (lam i : k) * levalUnit k (b i) g
      rw [map_sub, adjust, sub_sub_cancel]
    refine ⟨⟨(f - p, g), cond, (upper k _).sub_mem hf (upper_mono (by omega : n ≤ n + r) hp),
      hg⟩, Prod.ext ?_ gv⟩
    change block k n r (f - p) = u
    rw [map_sub, fu, block_zero n r hp, sub_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ kernel.symm).trans (φ.quotKerEquivOfSurjective onto)⟩

end Nodes

open Nodes

theorem finrank_H0_sub_finrank_H1_gluedLinesSections
    (k : Type u) [Field k] {s : ℕ} (a b lam : Fin s → kˣ) (ha : Function.Injective a) (n m : ℤ) :
    Module.Finite k ↥(gluedLinesSections k a b lam n m).H0 ∧
      Module.Finite k (gluedLinesSections k a b lam n m).H1 ∧
      (Module.finrank k ↥(gluedLinesSections k a b lam n m).H0 : ℤ)
        - Module.finrank k (gluedLinesSections k a b lam n m).H1 = n + m + 2 - s := by
  let r := ((s : ℤ) - n).toNat
  let t := (-m).toNat
  have hn : (s : ℤ) ≤ n + r + 1 := by unfold r; omega
  have hm : -1 ≤ m + t := by unfold t; omega
  have inc : infinity a b lam n m ≤ infinity a b lam (n + r) (m + t) :=
    fun z hz => ⟨hz.1, upper_mono (by omega : n ≤ n + r) hz.2.1,
      upper_mono (by omega : m ≤ m + t) hz.2.2⟩
  obtain ⟨e⟩ := blockEquiv a b lam ha n m r t
  have size := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at size
  have : Module.Finite k (Layer (infinity a b lam n m) (infinity a b lam (n + r) (m + t))) :=
    Module.Finite.equiv e.symm
  have : Module.Finite k ↥(infinity a b lam (n + r) (m + t) ⊓ positive a b lam) :=
    Module.Finite.equiv ((H0ker a b lam _ _).trans (H0 a b lam _ _))
  obtain ⟨finite, dim⟩ := layer_sup inc (positive a b lam)
  rw [sum_eq a b lam ha _ _ hn hm] at finite dim
  rw [size, ← (H0 a b lam n m).finrank_eq, ← (H0 a b lam (n + r) (m + t)).finrank_eq,
    ← (H1 a b lam n m).finrank_eq] at dim
  refine ⟨Module.Finite.equiv (H0ker a b lam n m),
    Module.Finite.equiv (H1 a b lam n m).symm, ?_⟩
  have large := rank_of_large a b lam (n + r) (m + t) ha hn
  omega

end TwoChartCech
