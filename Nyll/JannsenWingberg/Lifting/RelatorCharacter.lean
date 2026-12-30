/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Presentations.Profinite

/-! # Detecting invariant characters on a closed normal relator subgroup -/

public section

namespace JannsenWingberg

open ProCGroups.Presentations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type*} [Group A] [TopologicalSpace A] [T2Space A]

/-- Two characters on a single closed normal relator subgroup agree if they are invariant
under a subgroup and have the same values on conjugates by left-coset representatives. -/
theorem invariant_character_eq_of_relator_conjugates {ι : Type*} (r : G) (U : Subgroup G)
    (z : ι → G) (hz : ∀ g : G, ∃ u : U, ∃ i, g = u.val * z i)
    (b c : closedNormalClosure ({r} : Set G) →ₜ* A)
    (hb : ∀ u : U, ∀ n, b (MulAut.conjNormal u.val n) = b n)
    (hc : ∀ u : U, ∀ n, c (MulAut.conjNormal u.val n) = c n)
    (heq : ∀ i, b (MulAut.conjNormal (z i) ⟨r, subset_closedNormalClosure _ rfl⟩) =
      c (MulAut.conjNormal (z i) ⟨r, subset_closedNormalClosure _ rfl⟩)) :
    b = c := by
  let R : Set G := {r}
  let N := closedNormalClosure R
  let L : Subgroup N := b.toMonoidHom.eqLocus c.toMonoidHom
  let K := L.map N.subtype
  have hL : IsClosed (L : Set N) := isClosed_eq b.continuous_toFun c.continuous_toFun
  have hK : IsClosed (K : Set G) :=
    (closedNormalClosure_isClosed R).isClosedMap_subtypeVal _ hL
  have hNK : N ≤ K := by
    change (Subgroup.normalClosure R).topologicalClosure ≤ K
    apply Subgroup.topologicalClosure_minimal _ _ hK
    change Subgroup.closure (Group.conjugatesOfSet R) ≤ K
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨y, hy, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    have hy' : y = r := Set.mem_singleton_iff.mp hy
    subst y
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    obtain ⟨u, i, rfl⟩ := hz g
    let rn : N := ⟨r, subset_closedNormalClosure R rfl⟩
    let n := MulAut.conjNormal (u.val * z i) rn
    refine ⟨n, ?_, hg⟩
    change b n = c n
    have hn : n = MulAut.conjNormal u.val (MulAut.conjNormal (z i) rn) :=
      DFunLike.congr_fun
        (map_mul (MulAut.conjNormal : G →* MulAut N) u.val (z i)) rn
    rw [hn, hb, hc]
    exact heq i
  apply ContinuousMonoidHom.ext
  intro n
  obtain ⟨m, hm, hmn⟩ := hNK n.property
  have heq' : m = n := Subtype.ext hmn
  exact heq' ▸ hm

end JannsenWingberg
