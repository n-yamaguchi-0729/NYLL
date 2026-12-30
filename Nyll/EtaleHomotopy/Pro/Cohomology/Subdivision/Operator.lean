/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Evaluation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Model

/-!
# The subdivision operator and its homotopy

Evaluation of a model chain on each simplex extends to a morphism on
chains. Applying this construction to the subdivided chain and its
homotopy gives a chain endomorphism homotopic to the identity, both for
all singular chains and for the small chains of a cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive Convexity
open scoped Simplicial

universe u v s t

namespace EtaleHomotopy.Subdivision.AffineRestriction

variable {A : SSet.{u}} (a : AffineRestriction A)
  {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{u} C]
  (R : C) {m n : ℕ}

/-- Evaluate a fixed model chain on all simplices in degree `n`. -/
def extend (z : R ⟶ (chains R n).X m) : (A.chainComplex R).X n ⟶ (A.chainComplex R).X m :=
  Sigma.desc (f := fun _ : A _⦋n⦌ ↦ R) fun x ↦ z ≫ (a.evaluate R x).f m

/-- The extension is evaluation on each generator. -/
@[reassoc]
theorem ι_extend (x : A _⦋n⦌) (z : R ⟶ (chains R n).X m) :
    A.ιChainComplex x ≫ a.extend R z = z ≫ (a.evaluate R x).f m :=
  Sigma.ι_comp_desc (f := fun _ : A _⦋n⦌ ↦ R) (fun x ↦ z ≫ (a.evaluate R x).f m) x

/-- The chain boundary followed by extension evaluates the alternating
coface map of the model. -/
theorem ι_d_extend (x : A _⦋n + 1⦌) (z : R ⟶ (chains R n).X m) :
    A.ιChainComplex x ≫ (A.chainComplex R).d (n + 1) n ≫ a.extend R z =
      z ≫ (faces R n).f m ≫ (a.evaluate R x).f m := by
  rw [SSet.ιChainComplex_d_assoc, sum_comp, faces_evaluate]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_comp, ι_extend]

/-- Extending the model subdivision gives a chain map. -/
def sd : A.chainComplex R ⟶ A.chainComplex R where
  f n := a.extend R (sdModel R n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine SSet.chainComplex_hom_ext fun x ↦ ?_
    rw [ι_d_extend, ι_extend_assoc, HomologicalComplex.Hom.comm, ← Category.assoc, sdModel_d,
      Category.assoc]

/-- Subdivision of a generator. -/
@[reassoc]
theorem ι_sd (x : A _⦋n⦌) :
    A.ιChainComplex x ≫ (a.sd R).f n = sdModel R n ≫ (a.evaluate R x).f n :=
  a.ι_extend R x _

/-- Subdivision of a vertex fixes it. -/
theorem sd_zero : (a.sd R).f 0 = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [ι_sd, sdModel, unitSimplex_evaluate, Category.comp_id]

/-- The degree-`n` homotopy operator. -/
def homotopyF (n : ℕ) : (A.chainComplex R).X n ⟶ (A.chainComplex R).X (n + 1) :=
  a.extend R (homotopyModel R n)

/-- The homotopy operator vanishes on vertices. -/
theorem homotopyF_zero : a.homotopyF R 0 = 0 := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [homotopyF, ι_extend, homotopyModel, zero_comp, comp_zero]

/-- The chain homotopy identity in positive degrees. -/
theorem homotopyF_comm (n : ℕ) :
    𝟙 ((A.chainComplex R).X (n + 1)) =
      (A.chainComplex R).d (n + 1) n ≫ a.homotopyF R n +
        a.homotopyF R (n + 1) ≫ (A.chainComplex R).d (n + 2) (n + 1) + (a.sd R).f (n + 1) := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [Category.comp_id, comp_add, comp_add, ι_sd, homotopyF, homotopyF, ι_d_extend,
    ι_extend_assoc, HomologicalComplex.Hom.comm, ← Category.assoc (homotopyModel R (n + 1)),
    homotopyModel_d, sub_comp, sub_comp, unitSimplex_evaluate, Category.assoc]
  abel

/-- Subdivision is chain homotopic to the identity. -/
def homotopy : Homotopy (𝟙 (A.chainComplex R)) (a.sd R) where
  hom i j := if h : i + 1 = j then h ▸ a.homotopyF R i else 0
  zero i j h := by
    change ¬ i + 1 = j at h
    exact dite_eq_right h
  comm i := by
    rw [HomologicalComplex.id_f, Homotopy.prevD_chainComplex]
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add, dite_eq_left rfl, homotopyF_zero, zero_comp,
        zero_add, sd_zero]
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, dite_eq_left rfl, dite_eq_left rfl]
      exact a.homotopyF_comm R i

variable {B : SSet.{u}} (b : AffineRestriction B)

/-- Subdivision commutes with a map preserving affine restriction. -/
theorem sd_naturality (f : A ⟶ B)
    (hf : ∀ {m n : ℕ} (x : A _⦋n⦌) (g : Affine m n),
      f.app _ (a.act x g) = b.act (f.app _ x) g) :
    a.sd R ≫ SSet.chainComplexMap f R = SSet.chainComplexMap f R ≫ b.sd R := by
  ext n x
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_sd_assoc,
    SSet.ι_chainComplexMap_f_assoc, ι_sd]
  refine congrArg (sdModel R n ≫ ·) (SSet.chainComplex_hom_ext fun g ↦ ?_)
  rw [ι_evaluate_assoc, SSet.ι_chainComplexMap_f, ι_evaluate, hf]

end EtaleHomotopy.Subdivision.AffineRestriction
