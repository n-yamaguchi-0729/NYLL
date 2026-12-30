/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.LocalRing.Module
import StacksFrontier.RingTheory.LocalRing.ProjectiveDimension
import StacksFrontier.RingTheory.RegularLocalRing.GlobalDimension
import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay

/-! # Finite free resolutions over regular local rings -/

@[expose] public section

open CategoryTheory IsLocalRing

/-- A finite module over a regular local ring is free if its depth equals the dimension. -/
theorem Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : (Module.localDepth R M : WithBot ℕ∞) = ringKrullDim R) : Module.Free R M := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    let : Subsingleton M := hM
    exact Module.Free.of_subsingleton R M
  | inr hM =>
    let : Nontrivial M := hM
    have hdepth : Module.IsMaximalCohenMacaulay R M := by
      rw [Module.IsMaximalCohenMacaulay, ← Module.localDepth_eq_depth]
      exact h
    obtain ⟨rs, hmem, hreg, hlen⟩ :=
      exists_isRegular_length_eq_ringKrullDim_of_isMaximalCohenMacaulay R M hdepth
    exact regular_mcm_free R M ⟨rs, hmem, hreg, hlen⟩

universe u

namespace SchemeTheory.RegularLocalResolution.P2mAB.StablyFree

/-- A finite free resolution is built by taking a finite free presentation at each successor
stage and resolving its kernel. At length zero the module itself is finite free. -/
def HasFFR (R : Type u) [CommRing R] : ℕ → (K : Type u) → [AddCommGroup K] → [Module R K] → Prop
  | .zero, M, _, _ => And (Module.Finite R M) (Module.Free R M)
  | .succ n, M, _, _ =>
    let lifts (rank : ℕ) (projection : (Fin rank → R) →ₗ[R] M) : Prop :=
      And (Function.Surjective projection) (HasFFR R n (LinearMap.ker projection))
    Exists fun rank => Exists (lifts rank)

variable {R : Type u} [CommRing R]

lemma hasFFR_zero_iff (K : Type u) [AddCommGroup K] [Module R K] :
    HasFFR R 0 K ↔ Module.Finite R K ∧ Module.Free R K := Iff.rfl

lemma hasFFR_succ_iff (n : ℕ) (K : Type u) [AddCommGroup K] [Module R K] :
    HasFFR R (n + 1) K ↔ ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] K),
      Function.Surjective f ∧ HasFFR R n (LinearMap.ker f) := Iff.rfl

private theorem hasFFR_of_projectiveDimensionLE [IsNoetherianRing R] [IsLocalRing R]
    (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : HasProjectiveDimensionLE (ModuleCat.of R M) n) : HasFFR R n M := by
  induction n generalizing M with
  | zero =>
    let : Module.Projective R M :=
      (IsProjective.iff_projective (R := R) M).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h)
    exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩
  | succ n ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hfree : Projective (ModuleCat.of R (Fin k → R)) :=
      ModuleCat.projective_of_free (Module.Free.chooseBasis R (Fin k → R))
    have hker := ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff
      n hfree).mp h
    exact ⟨k, f, hf, ih (LinearMap.ker f) hker⟩

/-- The native finite free resolution obtained from the Stacks depth bound. -/
theorem hasFFR_of_le_depth [IsRegularLocalRing R] (d : ℕ) (hd : ringKrullDim R = d)
    (n : ℕ) (hn : n ≤ d) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ((d - n : ℕ) : ℕ∞) ≤ Module.localDepth R M) : HasFFR R n M := by
  rw [Module.localDepth_eq_depth] at h
  let X := ModuleCat.of R M
  apply hasFFR_of_projectiveDimensionLE n M
  apply (ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_free_finite X n).mpr
  obtain ⟨F, hF⟩ :=
    (IsRegularLocalRing.exists_leftResolution_free_finite_and_hasProjectiveDimensionLE hd.le).1
      X (d - n) h
  exact ⟨F, fun i hi => hF i (by omega)⟩

theorem hasFFR [IsRegularLocalRing R] (d : ℕ) (hd : ringKrullDim R = d) (K : Type u)
    [AddCommGroup K] [Module R K] [Module.Finite R K] : HasFFR R d K :=
  hasFFR_of_projectiveDimensionLE d K
    ((IsRegularLocalRing.exists_leftResolution_free_finite_and_hasProjectiveDimensionLE hd.le).2
      (ModuleCat.of R K))

end SchemeTheory.RegularLocalResolution.P2mAB.StablyFree
