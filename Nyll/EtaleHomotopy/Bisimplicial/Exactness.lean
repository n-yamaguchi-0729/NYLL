/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Representation
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Acyclicity after restricting an injective system

Positive exactness of the chains of operators suffices. The argument
only uses exactness at the middle term of three successive groups, so
it also works when a simplicial set of operators has several components.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

variable {J : Type} [SmallCategory J] (D : SimplicialObject J) (R : Ab.{u + 1}) (n : ℕ)

theorem operatorBoundary_comp : operatorBoundary D R (n + 1) ≫ operatorBoundary D R n = 0 := by
  apply NatTrans.ext
  funext j
  exact ((operatorChains D R).obj j).d_comp_d (n + 2) (n + 1) n

/-- Exactness of the presheaves of operators can be tested separately at each object. -/
theorem operatorBoundary_exact
    (h : ∀ j, ((operators D j).chainComplex R).ExactAt (n + 1)) :
    (ShortComplex.mk _ _ (operatorBoundary_comp D R n)).Exact := by
  let S := ShortComplex.mk _ _ (operatorBoundary_comp D R n)
  apply S.exact_iff_isZero_homology.mpr
  rw [Functor.isZero_iff]
  intro j
  let e := (evaluation Jᵒᵖ Ab.{u + 1}).obj j
  refine IsZero.of_iso ?_ (S.mapHomologyIso e).symm
  apply (S.map e).exact_iff_isZero_homology.mp
  exact (((operators D j.unop).chainComplex R).exactAt_iff' (n + 2) (n + 1) n
    (ChainComplex.prev ℕ _) (ChainComplex.next_nat_succ n)).mp (h j.unop)

variable (I : Jᵒᵖ ⥤ Ab.{u + 1}) [Injective I]

/-- A morphism into the cocycles lifts one degree lower by injectivity. -/
theorem operatorCochains_lift
    (h : ∀ j, ((operators D j).chainComplex R).ExactAt (n + 1))
    (z : R ⟶ (operatorCochains D I).X (n + 1))
    (hz : z ≫ (operatorCochains D I).d (n + 1) (n + 2) = 0) :
    ∃ y : R ⟶ (operatorCochains D I).X n, y ≫ (operatorCochains D I).d n (n + 1) = z := by
  let E := operatorHomEquiv D R (n + 1) I
  let f := E.symm z
  have ef : operatorHomEquiv D R (n + 1) I f = z := E.apply_symm_apply _
  have hf : operatorBoundary D R (n + 1) ≫ f = 0 := by
    apply (operatorHomEquiv D R (n + 2) I).injective
    erw [operatorHomEquiv_boundary, ef, hz, operatorHomEquiv_zero]
  let e := operatorBoundary_exact D R n h
  let g := e.descToInjective f hf
  refine ⟨operatorHomEquiv D R n I g, ?_⟩
  have hg : operatorBoundary D R n ≫ g = f := e.comp_descToInjective f hf
  exact (operatorHomEquiv_boundary D R n I g).symm.trans ((congrArg E hg).trans ef)

/-- Positive cohomology of the restriction of an injective coefficient system vanishes
if every presheaf of operators has vanishing homology in this degree. -/
theorem operatorCochains_exactAt
    (h : ∀ (R : Ab.{u + 1}) j, ((operators D j).chainComplex R).ExactAt (n + 1)) :
    (operatorCochains D I).ExactAt (n + 1) := by
  let K := operatorCochains D I
  let S := K.sc' n (n + 1) (n + 2)
  apply (K.exactAt_iff' n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ _)).mpr
  apply S.exact_iff_epi_toCycles.mpr
  obtain ⟨y, hy⟩ := operatorCochains_lift D _ n I (h _) S.iCycles S.iCycles_g
  have : IsSplitEpi S.toCycles := by
    refine IsSplitEpi.mk' ⟨y, ?_⟩
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, Category.id_comp]
    exact hy
  infer_instance

end EtaleHomotopy.Bisimplicial
