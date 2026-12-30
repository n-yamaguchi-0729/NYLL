/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Face
public import Nyll.EtaleHomotopy.Relative.SingularKan

/-!
# Mixed singular horns

Given two boundaries agreeing on all codimension-two intersections,
take the earlier faces from the second and the later faces from the
first. This is a compatible singular horn, so its missing face can
be filled. The choice only depends on the prescribed horn.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}} {x y : layer k Z _⦋k + 3⦌}

/-- The maps on the prescribed faces of a mixed horn. -/
def mixedFaces (x y : layer k Z _⦋k + 3⦌) (i j : Fin (k + 4)) (_hj : j ≠ i) :
    Δ[k + 2] ⟶ S Z :=
  SSet.yonedaEquiv.symm (actual ((layer k Z).δ j (if j < i then y else x)))

private theorem mixed_faces_comp (e : SameIntersections x y) (i j : Fin (k + 4))
    (hj : j ≠ i) (l : Fin (k + 3)) :
    stdSimplex.δ l ≫ mixedFaces x y i j hj ≫ includeSingular k Z =
      stdSimplex.δ l ≫ stdSimplex.δ j ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp, mixedFaces, Equiv.apply_symm_apply,
    include_actual, Equiv.apply_symm_apply]
  split
  · exact (e j l).symm
  · rfl

/-- The mixed horn is compatible because all its pairwise overlaps
agree with those of the first boundary. -/
theorem mixed_compatible (e : SameIntersections x y) (i : Fin (k + 4)) :
    horn.IsCompatible (mixedFaces x y i) := by
  rw [horn.isCompatible_iff]
  intro j l hj hl hjl
  apply (coskeleton_unit_simplex (S Z) (Nat.le_succ (k + 1))).injective
  dsimp only
  rw [Category.assoc, Category.assoc, mixed_faces_comp e, mixed_faces_comp e]
  exact (stdSimplex.facePairComplIso_hom_ι'_assoc j l hjl (SSet.yonedaEquiv.symm x)).symm.trans
    (stdSimplex.facePairComplIso_hom_ι_assoc j l hjl (SSet.yonedaEquiv.symm x))

/-- One chosen filler of the mixed horn, with face `i` left free. -/
def mixed (e : SameIntersections x y) (i : Fin (k + 4)) : S Z _⦋k + 3⦌ :=
  SSet.yonedaEquiv (mixed_compatible e i).liftOfKanComplex

private theorem mixed_face (e : SameIntersections x y) (i j : Fin (k + 4)) (hj : j ≠ i) :
    (S Z).δ j (mixed e i) = actual ((layer k Z).δ j (if j < i then y else x)) := by
  rw [mixed, ← stdSimplex.yonedaEquiv_δ_comp, (mixed_compatible e i).δ_liftOfKanComplex j hj,
    mixedFaces, Equiv.apply_symm_apply]

theorem mixed_lt (e : SameIntersections x y) (i j : Fin (k + 4)) (h : j < i) :
    (S Z).δ j (mixed e i) = actual ((layer k Z).δ j y) := by
  rw [mixed_face e i j h.ne, ite_eq_left h]

theorem mixed_gt (e : SameIntersections x y) (i j : Fin (k + 4)) (h : i < j) :
    (S Z).δ j (mixed e i) = actual ((layer k Z).δ j x) := by
  rw [mixed_face e i j h.ne', ite_eq_right (not_lt.mpr h.le)]

private theorem mixed_ext {x' y' : layer k Z _⦋k + 3⦌} (e : SameIntersections x y)
    (e' : SameIntersections x' y') (i : Fin (k + 4))
    (h : mixedFaces x y i = mixedFaces x' y' i) :
    mixed e i = mixed e' i := by
  unfold mixed
  congr 2

theorem mixed_zero (e : SameIntersections x y) :
    mixed e 0 = mixed (sameIntersections_refl x) 0 := by
  apply mixed_ext
  funext j _
  rw [mixedFaces, mixedFaces, ite_eq_right (not_lt.mpr (Fin.zero_le _)),
    ite_eq_right (not_lt.mpr (Fin.zero_le _))]

theorem mixed_last (e : SameIntersections x y) :
    mixed e (Fin.last _) = mixed (sameIntersections_refl y) (Fin.last _) := by
  apply mixed_ext
  funext j hj
  have h : j < Fin.last _ := lt_of_le_of_ne (Fin.le_last _) hj
  rw [mixedFaces, mixedFaces, ite_eq_left h, ite_eq_left h]

end EtaleHomotopy.Whitehead.Obstruction
