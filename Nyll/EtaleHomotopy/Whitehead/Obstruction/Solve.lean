/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Induction
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Changes
public import Nyll.EtaleHomotopy.Whitehead.Low.Lift
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Cylinder
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.ClassMap

/-!
# Solving a relative obstruction by changing the prescribed faces

A universal cocycle detecting liftability after a change of faces gives
the relative obstruction by pullback. Its restriction to the subspace
vanishes because the given map there already lifts. After refinement a
relative primitive prescribes a change fixing that subspace. The new
simplices then admit lifts, so the relative lift exists.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Coskeleton Singular LocalSystem

private theorem restrict_pulled_cocycle {X B D : SSet.{u}} {n : ℕ}
    (L : LocalSystem X Ab.{u}) (b : B ⟶ X) (r : D ⟶ B) (c : L.normalizedCocycles n) :
    (L.restrictNormalized (r ≫ b)).f n c.val =
      ((L.pullback b).restrictNormalized r).f n (normalizedCocycleMap (L.pull b) n c).val := by
  rw [L.restrictNormalized_comp]
  rfl

variable {k : ℕ} {Z : TopCat.{u}}

/-- A lift to the next coskeleton supplies an actual singular simplex
above each simplex in the new dimension. -/
private theorem lifted_simplices {A X : SSet.{u}} {n : ℕ}
    (a : A ⟶ (SSet.cosk (n + 1)).obj X) (b : A ⟶ (SSet.cosk n).obj X)
    (e : b = a ≫ lower X (Nat.le_succ n)) (x : A _⦋n + 1⦌) :
    ∃ u : X _⦋n + 1⦌, ((unit n).app X).app _ u = b.app _ x := by
  obtain ⟨u, hu⟩ := ((isIso_iff_bijective _).mp
    (unit_app X (le_refl (n + 1)))).surjective (a.app _ x)
  refine ⟨u, ?_⟩
  subst b
  have t := congrArg (fun g : X ⟶ (SSet.cosk n).obj X ↦ g.app _ u)
    (unit_lower X (Nat.le_succ n))
  exact t.symm.trans (congrArg ((lower X (Nat.le_succ n)).app _) hu)

/-- A normalized cocycle detecting liftability after changing the retained
faces solves one step of the relative obstruction problem. -/
theorem step_of_cocycle (c : (coefficients k Z).normalizedCocycles (k + 3))
    (H : ∀ {B : SSet.{u}} (b b' : B ⟶ layer k Z)
      (h : ∀ t : B _⦋k + 1⦌, b.app _ t = b'.app _ t),
      ((coefficients k Z).restrictNormalized b).f _ c.val =
        ((coefficients k Z).pullback b).normalizedCochains.d _ (k + 3) (changes b b' h) ↔
      ∀ x : B _⦋k + 3⦌, ∃ u : S Z _⦋k + 3⦌,
        (includeSingular k Z).app _ u = b'.app _ x) :
    Step Z k := by
  intro A B i _ a b e
  let L := coefficients k Z
  refine ⟨L.pullback b, normalizedCocycleMap (L.pull b) _ c, ?_, ?_⟩
  · have h := (H (i ≫ b) (i ≫ b) (fun _ ↦ rfl)).mpr
      (lifted_simplices (n := k + 2) a _ e)
    rw [changes_self] at h
    exact (restrict_pulled_cocycle L b i c).symm.trans (h.trans (map_zero _))
  · intro A' B' i' _ l r sq v hv hd
    obtain ⟨b', hb', w, hw⟩ := modify_changes i' (r ≫ b) v hv
    refine lift_coskeleton (n := k + 2) i' (l ≫ a) b' ?_ ((H (r ≫ b) b' w).mp ?_)
    · rw [hb', ← Category.assoc, ← sq.w, Category.assoc, e, Category.assoc]
    · rw [hw]
      exact (restrict_pulled_cocycle L b r c).trans hd.symm

end EtaleHomotopy.Whitehead.Obstruction
