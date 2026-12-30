module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections

/-!
# Exists linear Equiv cech H1 swap
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.Exists_linearEquiv_cechH1_swap

universe u v

theorem _root_.AlgebraicCurve.exists_linearEquiv_cechH1_swap
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    (S S' : Set (AlgebraicCurve.Place K F)) (D : AlgebraicCurve.Divisor K F) :
    ∃ e : AlgebraicCurve.cechH1 S S' D ≃ₗ[K] AlgebraicCurve.cechH1 S' S D,
      ∀ (f : F) (h : f ∈ AlgebraicCurve.lSpaceOn (S ∩ S') D) (h' : f ∈ AlgebraicCurve.lSpaceOn (S'
        ∩ S) D),
        e (Submodule.Quotient.mk ⟨f, h⟩) = Submodule.Quotient.mk ⟨f, h'⟩ := by
  let e := LinearEquiv.ofEq (AlgebraicCurve.lSpaceOn (S ∩ S') D)
    (AlgebraicCurve.lSpaceOn (S' ∩ S) D) (congrArg (fun U => AlgebraicCurve.lSpaceOn U D)
      (Set.inter_comm S S'))
  have ranges : (LinearMap.range (AlgebraicCurve.cechDiff S S' D)).map e.toLinearMap =
      LinearMap.range (AlgebraicCurve.cechDiff S' S D) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have cancel : ∀ U : Submodule K ↥(AlgebraicCurve.lSpaceOn (S ∩ S') D),
        e x ∈ U.map e.toLinearMap ↔ x ∈ U := by
      intro U
      constructor
      · rintro ⟨z, hz, he⟩
        have eq : z = x := e.injective he
        exact eq ▸ hz
      · exact fun hx => ⟨x, hx, rfl⟩
    rw [cancel, AlgebraicCurve.mem_range_cechDiff_iff, AlgebraicCurve.mem_range_cechDiff_iff]
    change (x : F) ∈ AlgebraicCurve.lSpaceOn S D ⊔ AlgebraicCurve.lSpaceOn S' D ↔
      (x : F) ∈ AlgebraicCurve.lSpaceOn S' D ⊔ AlgebraicCurve.lSpaceOn S D
    rw [sup_comm]
  exact ⟨Submodule.Quotient.equiv _ _ e ranges, fun _ _ _ => rfl⟩

end AlgebraicCurves.Cohomology.Proofs.Exists_linearEquiv_cechH1_swap
end ProofImplementation
