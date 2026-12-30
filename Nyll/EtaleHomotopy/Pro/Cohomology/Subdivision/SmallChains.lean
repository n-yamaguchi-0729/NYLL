/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Generators
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Iteration
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Operator

/-!
# Eventual smallness of singular chains

Subdivision preserves the chains that are small for a cover. For an
open cover, the mesh estimate for the signed model subdivision yields a
finite iteration taking each singular simplex into the small chains.
For integral coefficients this extends to arbitrary chains.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive Convexity
open scoped Simplicial

universe u v s t

namespace EtaleHomotopy.Subdivision

variable {X : TopCat.{u}} {I : Type t} (U : I → Set X)
  {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{u} C]
  (R : C) {n : ℕ}

/-- Subdivision of small chains agrees with subdivision in the ambient space. -/
theorem sd_small :
    (small U).sd R ≫ SSet.chainComplexMap (smallSimplices U).ι R =
      SSet.chainComplexMap (smallSimplices U).ι R ≫ (singular X).sd R :=
  (small U).sd_naturality R (singular X) _ (fun _ _ ↦ rfl)

/-- Iterating subdivision takes a restricted generator into the small
chains as soon as its mesh bound guarantees smallness. -/
theorem restrict_small_after (x : TopCat.toSSet.obj X _⦋n⦌) (k : ℕ)
    {r : ℝ} (g : Affine n n) (hg : VertexBound g r)
    (h : ∀ f : Affine n n, VertexBound f (ratio n ^ k * r) →
      restrict x f ∈ (smallSimplices U).obj _) :
    ∃ y : R ⟶ ((smallSimplices U).toSSet.chainComplex R).X n,
      y ≫ (SSet.chainComplexMap (smallSimplices U).ι R).f n =
        (TopCat.toSSet.obj X).ιChainComplex (restrict x g) ≫ (power ((singular X).sd R) k).f n := by
  induction k generalizing r g with
  | zero =>
    rw [pow_zero, one_mul] at h
    refine ⟨(smallSimplices U).toSSet.ιChainComplex ⟨restrict x g, h g hg⟩, ?_⟩
    rw [SSet.ι_chainComplexMap_f, power_zero, HomologicalComplex.id_f, Category.comp_id]
    rfl
  | succ k ih =>
    rw [power_succ, HomologicalComplex.comp_f, AffineRestriction.ι_sd_assoc]
    let H := (rightComp R ((SSet.chainComplexMap (smallSimplices U).ι R).f n)).range
    refine sdModel_mem R n _ H fun f hf ↦ ?_
    rw [AffineRestriction.ι_evaluate_assoc]
    rw [pow_succ, mul_assoc] at h
    exact ih (g.comp f) (hf.vertexBound hg) h

variable (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)

include hU hcover in
/-- Every generator becomes small after finitely many subdivisions. -/
theorem simplex_small_after (x : TopCat.toSSet.obj X _⦋n⦌) :
    ∃ k : ℕ, ∃ y : R ⟶ ((smallSimplices U).toSSet.chainComplex R).X n,
      y ≫ (SSet.chainComplexMap (smallSimplices U).ι R).f n =
        (TopCat.toSSet.obj X).ιChainComplex x ≫ (power ((singular X).sd R) k).f n := by
  obtain ⟨l, hl⟩ := exists_subdivision_depth U hU hcover x
  refine ⟨l, restrict_small_after U R x l _ (vertexBound_id n) ?_⟩
  rw [mul_one]
  exact hl

include hU hcover in
/-- Every integral singular chain becomes small after finitely many subdivisions. -/
theorem chain_small_after (z : integral.{u} ⟶
    ((TopCat.toSSet.obj X).chainComplex integral.{u}).X n) :
    ∃ k : ℕ, ∃ y : integral.{u} ⟶ ((smallSimplices U).toSSet.chainComplex integral.{u}).X n,
      y ≫ (SSet.chainComplexMap (smallSimplices U).ι integral.{u}).f n =
        z ≫ (power ((singular X).sd integral.{u}) k).f n :=
  integralChain_mem (eventualImage _ _ _ (sd_small U integral.{u}) integral.{u} n)
    (simplex_small_after U integral.{u} hU hcover) z

end EtaleHomotopy.Subdivision
