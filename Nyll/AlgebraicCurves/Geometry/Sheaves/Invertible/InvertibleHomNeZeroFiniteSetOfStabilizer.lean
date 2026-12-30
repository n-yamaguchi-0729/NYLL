/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackSectionEqZeroIffNotMem
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.FiniteSetOfMemIffMulMem

/-! # A nonzero section with finite translation stabilizer -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open scoped CategoryTheory.MonObj

theorem exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [IsIntegral X] [GrpObj (Over.mk t)] (hsm : Smooth t) :
    ∃ (L : X.Modules) (_ : Scheme.Modules.IsInvertible L) (θ : 𝟙_ X.Modules ⟶ L), θ ≠ 0 ∧
      Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
          Scheme.Modules.pullbackUnitHom z.left θ = 0 ↔ Scheme.Modules.pullbackUnitHom (z * x).left
            θ = 0} := by
  let origin : Spec (CommRingCat.of k) ⟶ X :=
    (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t).left
  obtain ⟨U, affine, mem, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := origin (IsLocalRing.closedPoint k)) trivial
  have finite :=
    Scheme.finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen
      k t (U : Set X)ᶜ U.isOpen.isClosed_compl U affine (compl_compl _).le (fun out => out mem)
  obtain ⟨M, inv, s, locus⟩ :=
    exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen k t U affine
  refine ⟨M, inv, s, ?_, finite.subset ?_⟩
  · intro zero
    refine (locus k origin).mp ?_ mem
    rw [zero, pullbackUnitHom_def]
    erw [Functor.map_zero, Limits.comp_zero]
    rfl
  · intro x fixed z
    exact (locus k z.left).symm.trans ((fixed z).trans (locus k (z * x).left))

end AlgebraicGeometry.Scheme.Modules
