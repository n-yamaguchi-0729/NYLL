/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Basic
public import StacksFrontier.AlgebraicTopology.TrivialBarComplexZModTwo

/-!
# The normalized local cochain complex

The dual Dold–Kan idempotent fixes precisely the cochains that vanish
on degenerate simplices. Restricting its codomain to these cochains
gives a retraction of their inclusion, with a homotopy in the reverse
direction. In particular this computes the original local cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Stacks.GroupCohomology.TrivialBar
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

/-- Every projected cochain vanishes on degenerate simplices. -/
theorem normalize_mem (v : L.cochains.X n) :
    (cosimplicialPInfty L.cosimplicial).f n v ∈ L.normalizedGroup n := by
  cases n with
  | zero => rw [normalizedGroup_zero]; exact AddSubgroup.mem_top _
  | succ n =>
    refine (L.mem_normalizedGroup_succ _).mpr fun i ↦ ?_
    exact ConcreteCategory.congr_hom (cosimplicialPInftyApp_comp_σ L.cosimplicial i) v

/-- Fixed cochains of the dual Dold–Kan projection are exactly the normalized ones. -/
theorem mem_normalizedGroup_iff (v : L.cochains.X n) :
    v ∈ L.normalizedGroup n ↔ (cosimplicialPInfty L.cosimplicial).f n v = v := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ n =>
      let a := AddCommGrpCat.ofHom (L.normalizedGroup (n + 1)).subtype
      have t : ∀ i : Fin (n + 1), a ≫ L.cosimplicial.σ i = 0 :=
        fun i ↦ ConcreteCategory.hom_ext _ _ fun w ↦
          (L.mem_normalizedGroup_succ w.val).mp w.property i
      exact ConcreteCategory.congr_hom (comp_cosimplicialPInftyApp L.cosimplicial a t) ⟨v, h⟩
  · intro h
    exact h ▸ L.normalize_mem v

theorem d_mem_normalizedGroup (m : ℕ) {v : L.cochains.X n} (h : v ∈ L.normalizedGroup n) :
    L.cochains.d n m v ∈ L.normalizedGroup m :=
  (L.mem_normalizedGroup_iff _).mpr
    ((ConcreteCategory.congr_hom ((cosimplicialPInfty L.cosimplicial).comm n m) v).symm.trans
      (congrArg (L.cochains.d n m) ((L.mem_normalizedGroup_iff v).mp h)))

/-- Normalized local cochains with the restricted alternating differential. -/
def normalizedCochains : CochainComplex Ab.{u} ℕ where
  X n := AddCommGrpCat.of (L.normalizedGroup n)
  d n m := AddCommGrpCat.ofHom
    (((L.cochains.d n m).hom.comp (L.normalizedGroup n).subtype).codRestrict
      (L.normalizedGroup m) fun v ↦ L.d_mem_normalizedGroup m v.property)
  shape i j h := ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom (L.cochains.shape i j h) v.val)
  d_comp_d' i j k _ _ := ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom (L.cochains.d_comp_d i j k) v.val)

/-- The inclusion of normalized cochains in the full complex. -/
def includeNormalized : L.normalizedCochains ⟶ L.cochains where
  f n := AddCommGrpCat.ofHom (L.normalizedGroup n).subtype
  comm' _ _ _ := rfl

/-- Projection to normalized local cochains. -/
def normalizeCochains : L.cochains ⟶ L.normalizedCochains where
  f n := AddCommGrpCat.ofHom (((cosimplicialPInfty L.cosimplicial).f n).hom.codRestrict
    (L.normalizedGroup n) (L.normalize_mem (n := n)))
  comm' i j _ := ConcreteCategory.hom_ext _ _ fun w ↦
    Subtype.ext (ConcreteCategory.congr_hom ((cosimplicialPInfty L.cosimplicial).comm i j) w)

theorem includeNormalized_normalizeCochains :
    L.includeNormalized ≫ L.normalizeCochains = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact ConcreteCategory.hom_ext _ _ fun w ↦
    Subtype.ext ((L.mem_normalizedGroup_iff w.val).mp w.property)

/-- Normalization is a homotopy equivalence of complexes. -/
def normalizedCochainsEquiv : HomotopyEquiv L.normalizedCochains L.cochains where
  hom := L.includeNormalized
  inv := L.normalizeCochains
  homotopyHomInvId := Homotopy.ofEq L.includeNormalized_normalizeCochains
  homotopyInvHomId := homotopyCosimplicialPInftyId L.cosimplicial

/-- The comparison in cohomology is induced by inclusion. -/
def normalizedCohomologyIso (n : ℕ) :
    L.normalizedCochains.homology n ≅ L.cohomology n :=
  L.normalizedCochainsEquiv.toHomologyIso n

end EtaleHomotopy.LocalSystem
