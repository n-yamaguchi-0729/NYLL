/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap

/-! # Testing membership by extending the quotient class -/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial
open scoped TensorProduct

theorem map_mem_iff_tmul_mkQ_piece_eq_zero
    (n : ℕ) (h : ℕ → ℕ) (B A : Type*) [CommRing B] [CommRing A] (φ : B →+* A)
    (P : Point B n h) (Q : Point A n h) (hQ : Q.I = P.I.map (MvPolynomial.map φ))
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) B) (hF : F.IsHomogeneous d) :
    MvPolynomial.map φ F ∈ Q.I ↔
      (let : Algebra B A := φ.toAlgebra
       (1 : A) ⊗ₜ[B] (Submodule.Quotient.mk ⟨F, hF⟩ : piece P.I d) = 0) := by
  let : Algebra B A := φ.toAlgebra
  obtain ⟨e, formula⟩ :=
    (exists_linearEquiv_baseChange_piece_map n B A P.I P.homogeneous).2 d
  rw [hQ]
  refine Iff.trans ?_ (map_eq_zero_iff e e.injective)
  rw [formula F hF]
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

end AlgebraicGeometry.HilbertFunctor
