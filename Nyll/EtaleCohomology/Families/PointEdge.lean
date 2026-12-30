/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.AffineCurveEdge
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.FiniteOverFieldRestriction

/-!
# Reading the edge map at a geometric point

The constant sheaf of integers on the spectrum of a separably closed
field is projective. Exactness of global sections then gives injectivity
as well as surjectivity, for arbitrary abelian coefficients.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsSepClosed k] {T : Scheme.{u}} (p : T ⟶ Spec (.of k))

/-- The edge map of a scheme over a geometric point is an isomorphism. -/
theorem bijective_edgeMap_of_isSepClosed
    (K : Sheaf (smallEtaleTopology T) Ab.{u + 1}) (n : ℕ) :
    Function.Bijective (edgeMap p n K) := by
  have hv (F : Sheaf (smallEtaleTopology (Spec (.of k))) Ab.{u + 1}) (i : ℕ) :
      Subsingleton (Sheaf.H.{u + 1} F (i + 1)) :=
    subsingleton_etaleCohomology_of_isFinite_of_isSepClosed (𝟙 (Spec (.of k))) F _ (Nat.succ_pos _)
  have hp : Projective (sectionSource (Spec (.of k))) :=
    projective_iff_subsingleton_ext_one.{u + 1}.mpr (fun {F} => hv F 0)
  have hs (F : Sheaf (smallEtaleTopology T) Ab.{u + 1}) (i : ℕ) :
      Function.Surjective (edgeMap p i F) :=
    surjective_edgeMap_of_directImage_vanishing p F (fun _ a => hv _ (a + 1)) i
  refine ⟨?_, hs K n⟩
  induction n generalizing K with
  | zero =>
    intro x y h
    rw [edgeMap_zero, edgeMap_zero] at h
    exact (edgeZeroEquiv p K).injective h
  | succ n ih =>
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let S := injectiveHullSeq K
    have hS := injectiveHullSeq_shortExact K
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    have hx' := (edgeMap_boundary p hS n y).symm.trans hx
    have he := exact_directImageδ p hS n
    let z := he.liftFromProjective (edgeMap p n S.X₃ y) hx'
    obtain ⟨w, hw⟩ := hs S.X₂ n z
    have h : w.comp (Ext.mk₀ S.g) (add_zero n) = y := by
      apply ih S.X₃
      rw [edgeMap_naturality, hw]
      exact he.liftFromProjective_comp _ hx'
    rw [← h, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end EtaleCohomology.Families
