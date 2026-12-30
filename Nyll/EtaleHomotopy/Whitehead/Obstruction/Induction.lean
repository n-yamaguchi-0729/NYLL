/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.AdjunctionCoskeleton
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Face
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Primitive
public import Nyll.EtaleHomotopy.Whitehead.RelativeSkeleton

/-!
# Induction on the target coskeleton

An obstruction to one more degree is measured by a relative cocycle
in degree k + 3. Only its pullback must be a relative coboundary.
In particular the refinement may be chosen after the cocycle is known.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead

open Coskeleton Singular

/-- A relative obstruction for a single step of the singular tower. -/
def Obstruction.Step (Z : TopCat.{u}) (k : ℕ) : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : A ⟶ (SSet.cosk (k + 3)).obj (S Z)) (b : B ⟶ Obstruction.layer k Z),
    i ≫ b = a ≫ lower (S Z) (Nat.le_succ (k + 2)) →
    ∃ (L : LocalSystem B Ab.{u}) (z : L.normalizedCocycles (k + 3)),
      (L.restrictNormalized i).f _ z.val = 0 ∧
      ∀ {A' B' : SSet.{u}} {i' : A' ⟶ B'} [Mono i'] {l : A' ⟶ A} {r : B' ⟶ B},
        CommSq l i' i r → ∀ v : (L.pullback r).normalizedCochains.X (k + 2),
          ((L.pullback r).restrictNormalized i').f _ v = 0 →
          (L.pullback r).normalizedCochains.d _ (k + 3) v =
            (L.restrictNormalized r).f _ z.val →
          ∃ y : B' ⟶ (SSet.cosk (k + 3)).obj (S Z), i' ≫ y = l ≫ a

namespace Test

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (p : Test) (r : Stage f) {Z : TopCat.{u}}

theorem solvable_step (h : ProHoPointedSSet.CohomologicalEquivalence f)
    {k : ℕ} (hs : Obstruction.Step Z k)
    (a : p.sub r ⟶ (SSet.cosk (k + 3)).obj (S Z))
    (ha : p.Solvable (a ≫ lower (S Z) (Nat.le_succ (k + 2)))) : p.Solvable a := by
  obtain ⟨s, d, b, hb⟩ := ha
  obtain ⟨L, z, hz, H⟩ := hs (p.inclusion s) (p.left d ≫ a) b
    (hb.trans (Category.assoc _ _ _).symm)
  obtain ⟨t, e, v, h₀, hv⟩ := p.exists_primitive s h L z hz
  obtain ⟨y, hy⟩ := H (p.square e) v h₀ hv
  refine ⟨t, e.comp d, y, ?_⟩
  rw [hy, p.left_comp, Category.assoc]

theorem solvable_low {N : ℕ} (h : N ≤ 2)
    (a : p.sub r ⟶ (SSet.cosk N).obj (S Z))
    (b : (SSet.skeletonOfMono (p.inclusion r) 3 : SSet) ⟶ (SSet.cosk N).obj (S Z))
    (e : intoSkeleton (p.inclusion r) 3 ≫ b = a) : p.Solvable a := by
  let i := p.inclusion r
  have := truncation_skeleton i 2
  have : IsIso ((SSet.truncation N).map (SSet.skeletonOfMono i 3).ι) :=
    inferInstanceAs (IsIso ((SSet.Truncated.trunc 2 N h).map
      ((SSet.truncation 2).map (SSet.skeletonOfMono i 3).ι)))
  refine p.solvable_of_extension r a (extend N (SSet.skeletonOfMono i 3).ι b) ?_
  change i ≫ _ = _
  exact (congrArg (fun k ↦ k ≫ extend N (SSet.skeletonOfMono i 3).ι b)
    (intoSkeleton_ι i 3).symm).trans (by rw [Category.assoc, comp_extend]; exact e)

theorem solvable_of_triangles (h : ProHoPointedSSet.CohomologicalEquivalence f)
    (hs : ∀ k, Obstruction.Step Z k) (N : ℕ)
    (a : p.sub r ⟶ (SSet.cosk N).obj (S Z))
    (b : (SSet.skeletonOfMono (p.inclusion r) 3 : SSet) ⟶ (SSet.cosk N).obj (S Z))
    (e : intoSkeleton (p.inclusion r) 3 ≫ b = a) : p.Solvable a := by
  induction N with
  | zero => exact p.solvable_low r (by decide) a b e
  | succ N ih =>
    by_cases hN : N + 1 ≤ 2
    · exact p.solvable_low r hN a b e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
    refine p.solvable_step r h (hs k) a (ih _ (b ≫ lower _ (Nat.le_succ _)) ?_)
    rw [← Category.assoc, e]

end Test

end EtaleHomotopy.Whitehead
