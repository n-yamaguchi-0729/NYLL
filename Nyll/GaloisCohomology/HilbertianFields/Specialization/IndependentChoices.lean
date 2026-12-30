/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Dimension

/-!
# Independent choices of parameter sets

Different coordinates can be specialized in different subsets. Each
allowed set need only meet every Hilbert subset of the affine line.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {K ι R : Type*} [Field K] [Finite ι] {f : ι → R → K}

/-- Simultaneous specialization with an independent choice of image
in each coordinate. -/
theorem exists_mem_hilbertFilter_pi
    (h : ∀ i, (comap (fun a => f i ∘ a) (hilbertFilter K Unit)).NeBot)
    {t : Set (ι → K)} (ht : t ∈ hilbertFilter K ι) :
    ∃ a : ι → R, (fun i => f i (a i)) ∈ t := by
  have he (i : ι) : ∃ D : Ultrafilter (Unit → R),
      IsHilbertPoint K (germTuple D (fun a => f i ∘ a)) := by
    have := h i
    obtain ⟨D, hD⟩ := Filter.exists_ultrafilter_le
      (comap (fun a => f i ∘ a) (hilbertFilter K Unit))
    exact ⟨D, isHilbertPoint_iff_tendsto.mpr (tendsto_iff_comap.mpr hD)⟩
  obtain ⟨J, U, a, ha⟩ := exists_hilbertPoint_pi (x := id) (f := f) he
  obtain ⟨j, hj⟩ := nonempty_of_mem (tendsto_def.mp (isHilbertPoint_iff_tendsto.mp ha) t ht)
  exact ⟨a j, hj⟩

/-- Every parameter is generically nonzero. -/
theorem eventually_forall_ne_zero_hilbertFilter (K ι : Type*) [Field K] [Finite ι] :
    ∀ᶠ a in hilbertFilter K ι, ∀ i, a i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  have h := hilbertSet_mem_hilbertFilter (s := ∅)
    (MvPolynomial.X_ne_zero (R := K) i)
    (fun b hb => (Finset.notMem_empty b hb).elim)
  filter_upwards [h] with a ha
  simpa only [MvPolynomial.eval_X] using ha.1

end HilbertianFields
