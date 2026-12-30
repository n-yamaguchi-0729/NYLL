/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearValue

/-!
# Valuations of residues

A set of admissible valuations gives a condition on the value graph.
Singletons select exact depths and open intervals select strict bounds.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Place

variable {L F : Type*} [Field L] [Field F] [Algebra L F]
variable (A : ValuationSubring L) (V : Place L F)

/-- Some residue in the value graph has valuation in the given set. -/
def residueValuationMem (f : F) (s : Set A.ValueGroup) : Prop :=
  ∃ a : L, (f, a) ∈ V.valueGraph ∧ A.valuation a ∈ s

/-- Fix the value of the valuation on a residue. -/
def HasValuation (f : F) (γ : A.ValueGroup) : Prop :=
  V.residueValuationMem A f {γ}

theorem hasValuation_iff (f : F) (γ : A.ValueGroup) :
    V.HasValuation A f γ ↔ ∃ a : L, V.HasValue f a ∧ A.valuation a = γ := Iff.rfl

/-- Specify a residue valuation by a parameter and exponent. -/
def HasDepth (f : F) (ϖ : L) (n : ℕ) : Prop :=
  V.residueValuationMem A f {A.valuation ϖ ^ n}

theorem hasDepth_iff (f : F) (ϖ : L) (n : ℕ) :
    V.HasDepth A f ϖ n ↔ ∃ a : L, V.HasValue f a ∧ A.valuation a = A.valuation ϖ ^ n := Iff.rfl

/-- Impose an open interval of values on a residue. -/
def DepthBetween (f : F) (ϖ : L) (m n : ℕ) : Prop :=
  V.residueValuationMem A f (Set.Ioo (A.valuation ϖ ^ n) (A.valuation ϖ ^ m))

theorem depthBetween_iff (f : F) (ϖ : L) (m n : ℕ) :
    V.DepthBetween A f ϖ m n ↔
      ∃ a : L, V.HasValue f a ∧ A.valuation ϖ ^ n < A.valuation a ∧ A.valuation a < A.valuation ϖ ^
        m := Iff.rfl

variable {A V}

theorem HasDepth.hasValuation {f : F} {ϖ : L} {n : ℕ} (h : V.HasDepth A f ϖ n) :
    V.HasValuation A f (A.valuation ϖ ^ n) := h

theorem HasValuation.mul {f g : F} {γ δ : A.ValueGroup} (hf : V.HasValuation A f γ) (hg :
  V.HasValuation A g δ) :
    V.HasValuation A (f * g) (γ * δ) := by
  obtain ⟨a, x, h⟩ := (V.hasValuation_iff A _ _).mp hf
  obtain ⟨b, y, k⟩ := (V.hasValuation_iff A _ _).mp hg
  exact ⟨a * b, x.mul y, (map_mul A.valuation a b).trans (congrArg₂ (· * ·) h k)⟩

theorem HasDepth.mul {f g : F} {ϖ : L} {m n : ℕ} (hf : V.HasDepth A f ϖ m) (hg : V.HasDepth A g ϖ
  n) :
    V.HasDepth A (f * g) ϖ (m + n) := by
  change V.HasValuation A (f * g) (A.valuation ϖ ^ (m + n))
  rw [pow_add]
  exact hf.hasValuation.mul hg.hasValuation

theorem HasDepth.pow {f : F} {ϖ : L} {n : ℕ} (hf : V.HasDepth A f ϖ n) (d : ℕ) :
    V.HasDepth A (f ^ d) ϖ (d * n) := by
  obtain ⟨a, value, depth⟩ := (V.hasDepth_iff A _ _ _).mp hf
  apply (V.hasDepth_iff A _ _ _).mpr
  refine ⟨a ^ d, value.pow d, ?_⟩
  rw [map_pow, depth, ← pow_mul, Nat.mul_comm]

variable (A V)

theorem hasValuation_algebraMap (c : L) : V.HasValuation A (algebraMap L F c) (A.valuation c) :=
  (V.hasValuation_iff A _ _).mpr ⟨c, V.hasValue_algebraMap c, rfl⟩

theorem hasDepth_algebraMap_pow (ϖ : L) (n : ℕ) : V.HasDepth A (algebraMap L F (ϖ ^ n)) ϖ n := by
  change V.HasValuation A (algebraMap L F (ϖ ^ n)) (A.valuation ϖ ^ n)
  rw [← map_pow A.valuation]
  exact V.hasValuation_algebraMap A _

theorem hasDepth_one_zero (ϖ : L) : V.HasDepth A (1 : F) ϖ 0 := by
  simpa only [pow_zero, map_one] using V.hasDepth_algebraMap_pow A ϖ 0

variable {A V}

private theorem transport (g : SemilinearAut L F)
    (hg : ∀ a : L, A.valuation (SemilinearAut.baseAut g a) = A.valuation a)
    {f : F} {s : Set A.ValueGroup} (h : V.residueValuationMem A f s) :
    (g • V).residueValuationMem A (g • f) s := by
  obtain ⟨a, value, mem⟩ := h
  have moved := HasValue.semilinear_smul g (show V.HasValue f a from value)
  exact ⟨SemilinearAut.baseAut g a, moved, (hg a).symm ▸ mem⟩

theorem HasValuation.smul (g : SemilinearAut L F)
    (hg : ∀ a : L, A.valuation (SemilinearAut.baseAut g a) = A.valuation a)
    {f : F} {γ : A.ValueGroup} (h : V.HasValuation A f γ) :
    (g • V).HasValuation A (g • f) γ := transport g hg h

theorem HasDepth.smul (g : SemilinearAut L F)
    (hg : ∀ a : L, A.valuation (SemilinearAut.baseAut g a) = A.valuation a)
    {f : F} {ϖ : L} {n : ℕ} (h : V.HasDepth A f ϖ n) :
    (g • V).HasDepth A (g • f) ϖ n := transport g hg h

theorem DepthBetween.smul (g : SemilinearAut L F)
    (hg : ∀ a : L, A.valuation (SemilinearAut.baseAut g a) = A.valuation a)
    {f : F} {ϖ : L} {m n : ℕ} (h : V.DepthBetween A f ϖ m n) :
    (g • V).DepthBetween A (g • f) ϖ m n := transport g hg h

variable (A V)

private theorem valueAt (hV : V.IsRational) {f : F} (mem : f ∈ V.toValuationSubring) :
    V.HasValue f (V.evalAt f) :=
  (V.hasValue_iff _ _).mpr ⟨mem, (V.algebraMap_evalAt hV mem).symm⟩

theorem HasValuation.eq_valuation_evalAt {f : F} {γ : A.ValueGroup} (hV : V.IsRational) (h :
  V.HasValuation A f γ) :
    γ = A.valuation (V.evalAt f) := by
  obtain ⟨a, value, eq⟩ := (V.hasValuation_iff A _ _).mp h
  exact eq.symm.trans (congrArg A.valuation (value.unique (valueAt V hV value.mem)))

theorem hasValuation_iff_valuation_evalAt (hV : V.IsRational) (f : F) (γ : A.ValueGroup) :
    V.HasValuation A f γ ↔ ∃ _ : f ∈ V.toValuationSubring, A.valuation (V.evalAt f) = γ := by
  constructor
  · intro witness
    obtain ⟨_, value, _⟩ := (V.hasValuation_iff A _ _).mp witness
    exact ⟨value.mem, (HasValuation.eq_valuation_evalAt A V hV witness).symm⟩
  · rintro ⟨mem, eq⟩
    exact ⟨V.evalAt f, valueAt V hV mem, eq⟩

theorem hasDepth_iff_valuation_evalAt (hV : V.IsRational) (f : F) (ϖ : L) (n : ℕ) :
    V.HasDepth A f ϖ n ↔ ∃ _ : f ∈ V.toValuationSubring, A.valuation (V.evalAt f) = A.valuation ϖ ^
      n :=
  V.hasValuation_iff_valuation_evalAt A hV f _

end AlgebraicCurve.Place

namespace ValuationSubring

variable {L F : Type*} [Field L] [Field F] [Algebra L F]

/-- The valuation lies in the singleton specified by the image of the parameter. -/
def IsAtDepth (O : ValuationSubring F) (f : F) (ϖ : L) (n : ℕ) : Prop :=
  O.valuation f ∈ ({O.valuation (algebraMap L F ϖ) ^ n} : Set O.ValueGroup)

theorem isAtDepth_iff (O : ValuationSubring F) (f : F) (ϖ : L) (n : ℕ) :
    O.IsAtDepth f ϖ n ↔ O.valuation f = O.valuation (algebraMap L F ϖ) ^ n := Set.mem_singleton_iff

variable {O : ValuationSubring F}

theorem IsAtDepth.mul {f g : F} {ϖ : L} {m n : ℕ} (hf : O.IsAtDepth f ϖ m) (hg : O.IsAtDepth g ϖ n)
  :
    O.IsAtDepth (f * g) ϖ (m + n) := by
  apply (O.isAtDepth_iff _ _ _).mpr
  rw [map_mul, pow_add]
  exact congrArg₂ (· * ·) ((O.isAtDepth_iff _ _ _).mp hf) ((O.isAtDepth_iff _ _ _).mp hg)

variable (O) in
theorem isAtDepth_algebraMap_pow (ϖ : L) (n : ℕ) : O.IsAtDepth (algebraMap L F (ϖ ^ n)) ϖ n :=
  (O.isAtDepth_iff _ _ _).mpr
    ((congrArg O.valuation (map_pow (algebraMap L F) ϖ n)).trans (map_pow _ _ _))

theorem isAtDepth_zero_of_isUnit {f : O} (hf : IsUnit f) (ϖ : L) : O.IsAtDepth (f : F) ϖ 0 :=
  (O.isAtDepth_iff _ _ _).mpr (((O.valuation_eq_one_iff f).mp hf).trans (pow_zero _).symm)

end ValuationSubring

end
