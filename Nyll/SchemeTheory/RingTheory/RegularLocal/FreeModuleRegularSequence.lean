/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.FreeModuleRegularSequenceAux

/-!
# Weak regular sequences on free modules

Weak regularity of a sequence on a nontrivial free module is equivalent to weak
regularity on the ring. The public statement uses the free-module comparison proved in
the auxiliary module.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace RingTheory_Sequence_isWeaklyRegular_of_free

open scoped Pointwise TensorProduct

theorem _root_.RingTheory.Sequence.isWeaklyRegular_of_free {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by
  let b := Module.Free.chooseBasis R M
  have : Nontrivial R := Module.nontrivial R M
  rw [b.repr.isWeaklyRegular_congr, RingTheory.Sequence.isWeaklyRegular_of_free_aux]
end RingTheory_Sequence_isWeaklyRegular_of_free
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
