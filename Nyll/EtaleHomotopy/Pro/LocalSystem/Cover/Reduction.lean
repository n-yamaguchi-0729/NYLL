/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.PullSequence
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Cartesian

/-!
# From integral homology on coverings to arbitrary local coefficients

The evaluation embedding into functions on a covering allows simultaneous
induction over all local systems. Surjectivity in degree `n` needs
injectivity in the same degree for the cokernel of that embedding.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  (f : Y ⟶ X)
  (hf : ∀ (L : LocalSystem X A) (M : A), QuasiIso ((L.functions M).pullCochains f))

include hf in
/-- Dimension shift from the systems of functions to every local system. -/
theorem isIso_pullCochains_of_functions (n : ℕ) (L : LocalSystem X A) :
    IsIso (homologyMap (L.pullCochains f) n) := by
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    have mono (K : LocalSystem X A) : Mono (homologyMap (K.pullCochains f) n) := by
      let e := K.evaluate K.allFibers
      have := hf K K.allFibers
      refine mono_pullCochains e (quotientMap e) (comp_quotientMap e) f
        (fun z ↦ quotientSplitting e z _ (K.evaluate_retractAt z)) n (by infer_instance) ?_
      intro i hi
      have := ih i (Nat.lt_of_succ_le hi.le) (quotient e)
      exact ⟨inferInstance, inferInstance⟩
    let e := L.evaluate L.allFibers
    have := hf L L.allFibers
    have epi : Epi (homologyMap (L.pullCochains f) n) := by
      refine epi_pullCochains e (quotientMap e) (comp_quotientMap e) f
        (fun z ↦ quotientSplitting e z _ (L.evaluate_retractAt z)) n (by infer_instance)
        (mono (quotient e)) ?_
      intro i hi
      have := ih i (Nat.lt_of_succ_le hi.le) (quotient e)
      infer_instance
    have := mono L
    exact isIso_of_mono_of_epi _

/-- It suffices to test integral homology on base changes along simplicial coverings. -/
theorem quasiIso_pullCochains_of_cover
    (h : ∀ {E F : SSet.{u}} (p : E ⟶ X) (q : F ⟶ Y) (g : F ⟶ E),
      CartesianCover p → IsPullback g q p f →
        QuasiIso (SSet.chainComplexMap g (AddCommGrpCat.of (ULift.{u} ℤ))))
    (L : LocalSystem X AddCommGrpCat.{u}) : QuasiIso (L.pullCochains f) := by
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    (isIso_pullCochains_of_functions f ?_ n L)⟩
  intro K M
  exact quasiIso_functions K M f
    (h _ _ _ (K.cartesianCover_homProjection M) (K.homCover_isPullback M f))

end EtaleHomotopy.LocalSystem
