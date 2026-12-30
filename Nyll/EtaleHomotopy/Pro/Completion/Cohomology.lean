/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationZero
public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton

/-!
# Constant coefficients in the stable range of a coskeleton

Cohomology in degree `q` only uses the simplices through dimension
`q + 1`. The comparison with any higher coskeleton is consequently
an isomorphism, also for coefficients in a preadditive category
with products and homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe u v s

namespace EtaleHomotopy

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A] [Preadditive A]

/-- An isomorphism on simplices of one dimension induces an isomorphism
of chains in that dimension. -/
theorem isIso_chainComplexMap_f [HasCoproducts.{u} A] (M : A)
    (f : X ⟶ Y) (n : ℕ) [IsIso (f.app (op ⦋n⦌))] :
    IsIso ((SSet.chainComplexMap f M).f n) :=
  inferInstanceAs (IsIso ((sigmaConst.obj M).map (f.app (op ⦋n⦌))))

variable [HasProducts.{u} A] [CategoryWithHomology A] (M : A)

/-- Degrees through `q + 1` suffice for degree `q` simplicial cohomology. -/
theorem isIso_cohomologyMap_of_truncation (f : X ⟶ Y) (q : ℕ)
    (h : ∀ m ≤ q + 1, IsIso (f.app (op ⦋m⦌))) :
    IsIso ((simplicialCohomology M q).map f.op) := by
  rw [isIso_simplicialCohomology_map_iff]
  apply (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap f (op M)) q).mp
  rw [quasiIsoAt_iff]
  have step (m : ℕ) (hm : m ≤ q + 1) : IsIso ((SSet.chainComplexMap f (op M)).f m) := by
    have := h m hm
    exact isIso_chainComplexMap_f (op M) f m
  have hn : (ComplexShape.down ℕ).next q ≤ q + 1 := by
    cases q with
    | zero => rw [ChainComplex.next_nat_zero]; decide
    | succ q => rw [ChainComplex.next_nat_succ]; omega
  have : IsIso ((shortComplexFunctor _ _ q).map (SSet.chainComplexMap f (op M))) :=
    @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (step _ (ChainComplex.prev ℕ q).le)
      (step _ (Nat.le_succ q)) (step _ hn)
  infer_instance

namespace Coskeleton

/-- The unit of a coskeleton is a cohomology isomorphism below its degree. -/
theorem isIso_unit_cohomology (X : SSet.{u}) {q n : ℕ} (h : q < n) :
    IsIso ((simplicialCohomology M q).map ((unit n).app X).op) :=
  isIso_cohomologyMap_of_truncation M _ q fun _ hm ↦ unit_app X (hm.trans h)

end Coskeleton

end EtaleHomotopy
