/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Noetherian.Basic
import StacksFrontier.Algebra.Module.Adequate.FiniteTypeSubalgebras
import StacksFrontier.RingTheory.Etale.CountableFaithfullyFlatModel
import StacksFrontier.Cotangent.Henselization

/-!
# Reduction to countable noetherian rings

Properties preserved by directed colimits of rings may be checked on the
finitely generated subrings. The relation `p = 0` is retained at all stages.
-/

@[expose] public section

open CategoryTheory Limits Stacks.Adequate

universe u

namespace CommRingCat

/-- Noetherian approximation by countable rings in a prescribed characteristic. -/
theorem of_countable_noetherian (P : CommRingCat.{u} → Prop) (p : ℕ)
    (hsmall : ∀ (A : Type u) [CommRing A] [Nontrivial A] [Countable A] [IsNoetherianRing A],
      (p : A) = 0 → P (CommRingCat.of A))
    (hlim : ∀ {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
      (D : I ⥤ CommRingCat.{u}) (c : Cocone D), IsColimit c → (∀ i, P (D.obj i)) → P c.pt)
    (R : Type u) [CommRing R] [Nontrivial R] (hp : (p : R) = 0) :
    P (CommRingCat.of R) := by
  let A : Subalgebra ℤ R := ⊥
  have hA : Algebra.FiniteType ℤ A := A.fg_iff_finiteType.mp Subalgebra.fg_bot
  let F := forget₂ (CommAlgCat.{u} A) CommRingCat.{u}
  have : PreservesColimitsOfShape (FgSubalgebras A R) F :=
    CommAlgCat.preservesColimitsOfShape_forget₂CommRingCat A _
  refine hlim (fgSubalgebraDiagram A R ⋙ F) (F.mapCocone (fgSubalgebraCocone A R))
    (isColimitOfPreserves F (isColimit_fgSubalgebraCocone A R)) ?_
  intro i
  let S := i.val.restrictScalars ℤ
  have hS := hA.trans (i.val.fg_iff_finiteType.mp i.property)
  have : Countable S := Subalgebra.countable_of_fg (S.fg_iff_finiteType.mpr hS)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ i.val
  apply hsmall S
  exact Subtype.ext (show S.val (p : S) = S.val 0 by rw [map_natCast, map_zero]; exact hp)

end CommRingCat
