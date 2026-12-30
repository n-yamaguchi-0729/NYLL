/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistFiniteCohomology
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Tactic.SplitIfs

/-!
# Global sections of nonnegative projective twists

The Laurent comparison identifies the homogeneous monomial map with
the diagonal cocycle of Stacks. On the projective point, its unique
chart already computes the sections for nonnegative twists.
-/

@[expose] public section

noncomputable section

namespace ProjSpaceCech.Twist

universe u

open Stacks.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] {n : ℕ} (d : ℤ)

/-- The vertex corresponding to a single chart. -/
def vtx (j : Fin (n + 1)) : Idx n 0 :=
  ⟨fun _ => j, fun a b h => False.elim (h.ne (Fin.ext (by omega)))⟩

/-- The degree-zero cochain obtained by restricting a common polynomial. -/
def constSec : (Mon n d ∅ →₀ R) →ₗ[R] cochain R n d 0 :=
  LinearMap.pi fun s => Finsupp.lmapDomain R R (Mon.incl n d (Finset.empty_subset (Idx.img n s)))

theorem constSec_mem_ker (g : Mon n d ∅ →₀ R) :
    constSec R d g ∈ LinearMap.ker (Twist.d R n d 0) := by
  apply LinearMap.mem_ker.mpr
  funext s
  rw [d_apply, Fin.sum_univ_two]
  have same (j : Fin 2) :
      faceRes R n d s j (constSec R d g (Idx.face n s j)) =
        Finsupp.mapDomain (Mon.incl n d (Finset.empty_subset (Idx.img n s))) g := by
    rw [constSec, LinearMap.pi_apply, faceRes, ← LinearMap.comp_apply,
      ← Finsupp.lmapDomain_comp]
    rfl
  simp only [same, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    add_neg_cancel, Pi.zero_apply]

/-- The canonical homogeneous-monomial map to actual degree-zero Čech
cohomology. -/
def constSectionMap : (Mon n d ∅ →₀ R) →ₗ[R] H R n d 0 :=
  (constSec R d).codRestrict (LinearMap.ker (Twist.d R n d 0))
    (constSec_mem_ker R d)

/-- The map to global sections retains each monomial coefficient, as
can be read on any one coordinate chart. -/
theorem constSectionMap_injective : Function.Injective (constSectionMap R (n := n) d) := by
  intro x y hxy
  have hcochain : constSec R d x = constSec R d y := congrArg Subtype.val hxy
  have hchart := congrFun hcochain (vtx (0 : Fin (n + 1)))
  change Finsupp.mapDomain (Mon.incl n d (Finset.empty_subset _)) x =
    Finsupp.mapDomain (Mon.incl n d (Finset.empty_subset _)) y at hchart
  exact Finsupp.mapDomain_injective (Mon.incl_injective n d _) hchart

private theorem constSection_laurent (g : Mon n d ∅ →₀ R) :
    laurentCycles R d n 0 (constSectionMap R d g) =
      laurentDiagonalCocycle R n d (chartCoordinates R d ∅ ∅ Finset.coe_empty g) := by
  apply Subtype.ext
  apply (ordChartEquiv R n d 0).injective
  funext s
  apply Subtype.ext
  change ((ordChartEquiv R n d 0 (laurentCoordinates R d n 0 (constSec R d g)) s :
    twistChart R n d (Set.range s.val)) : MonExp n →₀ R) =
      laurentDiagonalCochain R n d (chartCoordinates R d ∅ ∅ Finset.coe_empty g)
        (Finset.univ.image s.val)
  erw [read_chart, laurentDiagonalCochain_apply,
    ite_eq_left (card_image_univ_of_strictMono s.property),
    constSec, LinearMap.pi_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

theorem constSectionMap_surjective (hd : 0 ≤ d) :
    Function.Surjective (constSectionMap R (n := n) d) := by
  intro f
  by_cases h : 0 < n
  · obtain ⟨z, hz⟩ := (laurentCechCohomologyZeroEquiv (R := R) (d := d) h).surjective
      (laurentCycles R d n 0 f)
    obtain ⟨g, rfl⟩ :=
      (chartCoordinates R d ∅ (∅ : Set (Fin (n + 1))) Finset.coe_empty).surjective z
    refine ⟨g, (laurentCycles R d n 0).injective ?_⟩
    rw [constSection_laurent]
    exact hz
  · have := Nat.eq_zero_of_not_pos h
    subst n
    let s := vtx (0 : Fin (0 + 1))
    have surj : Function.Surjective (Mon.incl 0 d (Finset.empty_subset (Idx.img 0 s))) := by
      intro a
      refine ⟨⟨a.val, a.property.1, ?_⟩, Subtype.ext rfl⟩
      intro j _
      have deg : a.val 0 = d := by
        have h := a.property.1
        change ∑ i : Fin 1, a.val i = d at h
        simpa only [Fin.sum_univ_one] using h
      rw [Fin.fin_one_eq_zero j, deg]
      exact hd
    obtain ⟨g, hg⟩ := Finsupp.mapDomain_surjective surj (f.val s)
    refine ⟨g, Subtype.ext ?_⟩
    funext t
    have same : t = s := Subtype.ext (funext fun _ => Fin.ext (by omega))
    subst t
    exact hg

/-- Explicit homogeneous monomial coordinates on the global sections
of a nonnegative projective twist. -/
def globalSectionsEquiv (hd : 0 ≤ d) : (Mon n d ∅ →₀ R) ≃ₗ[R] H R n d 0 :=
  LinearEquiv.ofBijective (constSectionMap R d)
    ⟨constSectionMap_injective R d, constSectionMap_surjective R d hd⟩

end ProjSpaceCech.Twist
