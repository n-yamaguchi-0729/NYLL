/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Simplicial homotopy extension with a Kan target

Restriction on internal mapping objects is a Kan fibration. Lifting
an edge from either end thus extends a cylinder homotopy along any
monomorphism. We will use this to make a homotopy square strict.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EtaleHomotopy.Whitehead

variable {A B K : SSet.{u}}

/-- Either inclusion of a vertex in the interval is an anodyne extension. -/
theorem anodyne_vertex (j : Fin 2) :
    SSet.anodyneExtensions (SSet.stdSimplex.{u}.δ j) := by
  let i := j.rev
  have h : j ≠ i := by unfold i; fin_cases j <;> decide
  have e : SSet.horn.{u} 1 i = SSet.stdSimplex.face {j}ᶜ := by
    refine le_antisymm ?_ (SSet.face_le_horn j i h)
    rw [SSet.horn_eq_iSup]
    refine iSup_le fun k ↦ ?_
    have hk : k.val ≠ i := k.property
    have t : k.val = j := by
      revert hk
      generalize k.val = l
      unfold i
      fin_cases l <;> fin_cases j <;> decide
    rw [t]
  have a := SSet.anodyneExtensions.horn_ι.{u} i
  rw [e] at a
  rw [← SSet.stdSimplex.faceSingletonComplIso_hom_ι]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _) a

/-- Extend a homotopy given on a subcomplex, with a prescribed lift
over one of the two vertices. -/
theorem extend_cylinder (i : A ⟶ B) [Mono i] [SSet.KanComplex K]
    (H : A ⊗ Δ[1] ⟶ K) (j : Fin 2) (f : B ⟶ K)
    (h : A ◁ SSet.stdSimplex.δ j ≫ H = fst A Δ[0] ≫ i ≫ f) :
    ∃ G : B ⊗ Δ[1] ⟶ K, i ▷ Δ[1] ≫ G = H ∧
      B ◁ SSet.stdSimplex.δ j ≫ G = fst B Δ[0] ≫ f := by
  let a := curry (fst B Δ[0] ≫ f)
  let b := curry H
  let p := (MonoidalClosed.pre i).app K
  have sq : CommSq a (SSet.stdSimplex.δ j) p b := by
    constructor
    apply uncurry_injective
    unfold a b p
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry,
      whiskerRight_fst_assoc, h]
  have : HasLiftingProperty (SSet.stdSimplex.δ j) p :=
    anodyne_vertex j p (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  refine ⟨uncurry sq.lift, ?_, ?_⟩
  · rw [← uncurry_pre_app]
    exact (congrArg uncurry sq.fac_right).trans (uncurry_curry H)
  · rw [← uncurry_natural_left, sq.fac_left]
    exact uncurry_curry _

end EtaleHomotopy.Whitehead
