/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Generators of integral chains

A subgroup of the group of integral chains containing each simplex is
the whole group. The argument uses the universal property of the chain
coproduct and evaluation of a homomorphism from the integers.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace EtaleHomotopy.Subdivision

/-- Integral coefficients in the same universe as the singular simplices. -/
abbrev integral : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- Evaluating a map from the integers commutes with postcomposition. -/
theorem integral_naturality {M N : AddCommGrpCat.{u}} (x : integral ⟶ M) (f : M ⟶ N) :
    AddCommGrpCat.uliftZMultiplesAddEquiv N (x ≫ f) =
      f (AddCommGrpCat.uliftZMultiplesAddEquiv M x) := rfl

/-- To show that a subgroup contains all chains, it suffices to test
the generators indexed by individual simplices. -/
theorem integralChain_mem {A : SSet.{u}} {n : ℕ}
    (H : AddSubgroup (integral.{u} ⟶ (A.chainComplex integral).X n))
    (h : ∀ x : A _⦋n⦌, A.ιChainComplex x ∈ H) (z : integral ⟶ (A.chainComplex integral).X n) :
    z ∈ H := by
  let B := AddCommGrpCat.of H
  let e := AddCommGrpCat.uliftZMultiplesAddEquiv ((A.chainComplex integral).X n)
  let e' := AddCommGrpCat.uliftZMultiplesAddEquiv B
  let j : B ⟶ (A.chainComplex integral).X n :=
    AddCommGrpCat.ofHom (e.toAddMonoidHom.comp H.subtype)
  let φ : (A.chainComplex integral).X n ⟶ B :=
    Sigma.desc (f := fun _ : A _⦋n⦌ ↦ integral) fun x ↦ e'.symm ⟨_, h x⟩
  have hφ : φ ≫ j = 𝟙 _ := by
    refine SSet.chainComplex_hom_ext fun x ↦ ?_
    rw [Category.comp_id, ← Category.assoc]
    have hx : A.ιChainComplex x ≫ φ = e'.symm ⟨_, h x⟩ :=
      Sigma.ι_comp_desc (f := fun _ : A _⦋n⦌ ↦ integral) (fun x ↦ e'.symm ⟨_, h x⟩) x
    rw [hx]
    apply e.injective
    change j (e' (e'.symm ⟨_, h x⟩)) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  have hz : (e' (z ≫ φ)).val = z := by
    apply e.injective
    change e ((z ≫ φ) ≫ j) = _
    rw [Category.assoc, hφ, Category.comp_id]
  exact hz ▸ (e' (z ≫ φ)).property

end EtaleHomotopy.Subdivision
