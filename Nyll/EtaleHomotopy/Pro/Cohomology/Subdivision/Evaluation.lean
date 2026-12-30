/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.AffineChains
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Cover

/-!
# Evaluation of affine chains

Both singular simplices and small singular simplices admit restriction
along arbitrary affine maps. This is the only extra structure needed to
evaluate the model subdivision and homotopy on a simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive Convexity
open scoped Simplicial

universe u v s t

namespace EtaleHomotopy.Subdivision

/-- A simplicial set with a compatible operation of affine restriction. -/
structure AffineRestriction (A : SSet.{u}) where
  /-- Restriction along an affine map. -/
  act {m n : ℕ} (x : A _⦋n⦌) (f : Affine m n) : A _⦋m⦌
  /-- Restriction along the identity fixes each simplex. -/
  act_id {n : ℕ} (x : A _⦋n⦌) : act x (ConvexSpace.AffineMap.id _) = x
  /-- Restriction respects composition. -/
  act_comp {l m n : ℕ} (x : A _⦋n⦌) (f : Affine m n) (g : Affine l m) :
    act x (f.comp g) = act (act x f) g
  /-- Affine face inclusions act as ordinary face maps. -/
  act_face {n : ℕ} (x : A _⦋n + 1⦌) (i : Fin (n + 2)) : act x (face i) = A.δ i x

/-- Affine restriction on singular simplices. -/
def singular (X : TopCat.{u}) : AffineRestriction (TopCat.toSSet.obj X) where
  act := restrict
  act_id := restrict_id
  act_comp := restrict_comp
  act_face := restrict_face

/-- Affine restriction on small singular simplices. -/
def small {X : TopCat.{u}} {I : Type t} (U : I → Set X) :
    AffineRestriction (smallSimplices U).toSSet where
  act x f := ⟨restrict x.val f, restrict_mem_smallSimplices U x.property f⟩
  act_id _ := rfl
  act_comp _ _ _ := rfl
  act_face _ _ := rfl

namespace AffineRestriction

variable {A : SSet.{u}} (a : AffineRestriction A)
  {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{u} C]
  (R : C) {l m n : ℕ}

/-- Evaluate a chain of affine simplices on a fixed simplex, in degree `m`. -/
def evaluateF (x : A _⦋n⦌) (m : ℕ) : (chains R n).X m ⟶ (A.chainComplex R).X m :=
  Sigma.desc (f := fun _ : Affine m n ↦ R) fun g ↦ A.ιChainComplex (a.act x g)

/-- Evaluation on a generator. -/
@[reassoc]
theorem ι_evaluateF (x : A _⦋n⦌) (g : Affine m n) :
    (affineSet n).ιChainComplex g ≫ a.evaluateF R x m = A.ιChainComplex (a.act x g) :=
  Sigma.ι_comp_desc (f := fun _ : Affine m n ↦ R) (fun g ↦ A.ιChainComplex (a.act x g)) g

/-- Evaluation respects the chain boundary. -/
def evaluate (x : A _⦋n⦌) : chains R n ⟶ A.chainComplex R where
  f := a.evaluateF R x
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine SSet.chainComplex_hom_ext fun g ↦ ?_
    rw [ι_evaluateF_assoc, SSet.ιChainComplex_d, SSet.ιChainComplex_d_assoc, sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zsmul_comp, ι_evaluateF, ← a.act_face, ← a.act_comp]
    rfl

/-- Evaluation sends an affine simplex to the corresponding restriction. -/
@[reassoc]
theorem ι_evaluate (x : A _⦋n⦌) (g : Affine m n) :
    (affineSet n).ιChainComplex g ≫ (a.evaluate R x).f m = A.ιChainComplex (a.act x g) :=
  a.ι_evaluateF R x g

/-- Evaluation of the identity simplex gives the original generator. -/
theorem unitSimplex_evaluate (x : A _⦋n⦌) :
    unitSimplex R n ≫ (a.evaluate R x).f n = A.ιChainComplex x := by
  rw [unitSimplex, ι_evaluate, act_id]

/-- Restriction by an affine simplex may be done before or after evaluation. -/
theorem evaluate_act (x : A _⦋n⦌) (f : Affine m n) (l : ℕ) :
    (SSet.chainComplexMap f.toSSetMap R).f l ≫ (a.evaluate R x).f l =
      (a.evaluate R (a.act x f)).f l := by
  refine SSet.chainComplex_hom_ext fun g ↦ ?_
  rw [SSet.ι_chainComplexMap_f_assoc, ι_evaluate, ι_evaluate, ← a.act_comp]
  rfl

/-- A model chain applied to the alternating boundary of a simplex can
be computed by summing its evaluations on individual faces. -/
theorem faces_evaluate (x : A _⦋n + 1⦌) (z : R ⟶ (chains R n).X m) :
    z ≫ (faces R n).f m ≫ (a.evaluate R x).f m =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • z ≫ (a.evaluate R (A.δ i x)).f m := by
  rw [faces_f, sum_comp, comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_comp, comp_zsmul, evaluate_act, act_face]

end AffineRestriction

end EtaleHomotopy.Subdivision
