/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Small
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Closed

/-!
# Uniform subdivision on compact subsets

For each integer threshold take the simplicial subset on which all
larger grids send every point of the simplex into the small realization.
These subsets exhaust the whole singular complex. Compactness provides
a common threshold.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial SSet

universe u v

namespace EtaleHomotopy.Grid

variable {J : Type v} {Z : TopCat.{u}} (U : J → Set Z)

/-- All simplices on which every grid above the threshold works. -/
def stage (l : ℕ) : (TopCat.toSSet.obj Z).Subcomplex where
  obj n := {x | ∀ k : ℕ, l ≤ k → ∀ s, track (k + 1) Z (point x s) 1 ∈ smallImage U}
  map {n m} f := by
    rintro x hx k hk s
    change track (k + 1) Z (point ((TopCat.toSSet.obj Z).map f.unop.op x) s) 1 ∈ _
    rw [point_map]
    exact hx k hk _

theorem stage_mono : Monotone (stage U) :=
  fun _ _ h _ _ hx k hk s ↦ hx k (h.trans hk) s

variable (hU : ∀ j, IsOpen (U j)) (hcover : ∀ z, ∃ j, z ∈ U j)

include hU hcover

/-- The union of the stages is the whole singular simplicial set. -/
theorem iSup_stage : ⨆ l, stage U l = ⊤ := by
  rw [← top_le_iff]
  rintro ⟨⟨n⟩⟩ x _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  let σ := TopCat.toSSetObjEquiv Z (op ⦋n⦌) x
  obtain ⟨l, hl⟩ := exists_size (fun j ↦ σ ⁻¹' U j)
    (fun j ↦ (hU j).preimage σ.continuous) (fun s ↦ hcover (σ s))
  exact ⟨l, fun k hk ↦ track_one_mem U x (k + 1) (hl _ (Nat.lt_succ_of_le hk))⟩

/-- A common grid size works for all points of any compact family. -/
theorem compact_mem {S : Set |TopCat.toSSet.obj Z|} (hS : IsCompact S) :
    ∃ l : ℕ, ∀ k : ℕ, l ≤ k → ∀ p ∈ S, track (k + 1) Z p 1 ∈ smallImage U := by
  obtain ⟨l, hl⟩ := CW.exists_stage (stage U) (stage_mono U) (iSup_stage U hU hcover) hS
  refine ⟨l, fun k hk p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := hl hp
  obtain ⟨_, x, s, rfl⟩ := exists_point q
  rw [← point_naturality]
  exact x.property k hk s

end EtaleHomotopy.Grid
