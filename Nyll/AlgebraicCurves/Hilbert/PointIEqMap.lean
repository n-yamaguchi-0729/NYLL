/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap

/-! # Base change of points with a fixed Hilbert function -/

public section

namespace AlgebraicGeometry.HilbertFunctor

open scoped TensorProduct

private theorem HasRank.extend {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] {r : ℕ} (h : HasRank A M r)
    (B : Type*) [CommRing B] [Algebra A B] : HasRank B (B ⊗[A] M) r := by
  have : Module.Projective A M := h.1
  refine ⟨Module.Projective.tensorProduct, fun q => ?_⟩
  rw [Module.rankAtStalk_baseChange]
  exact h.2 _

theorem exists_point_I_eq_map (n : ℕ) (h : ℕ → ℕ) (A : Type*) (B : Type*)
    [CommRing A] [CommRing B] [Algebra A B] (P : Point A n h) :
    ∃ Q : Point B n h, Q.I = P.I.map (MvPolynomial.map (algebraMap A B)) := by
  obtain ⟨graded, changeRing⟩ := exists_linearEquiv_baseChange_piece_map n A B P.I P.homogeneous
  refine ⟨⟨_, graded, fun d => ?_⟩, rfl⟩
  exact ((P.pieces d).extend B).transport (changeRing d).choose

end AlgebraicGeometry.HilbertFunctor
