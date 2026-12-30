/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.SequentialLimit
public import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Elements of a sequential module limit

For a tower indexed by the opposite of the natural numbers, compatibility
with the consecutive maps gives an element of the categorical limit.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite EtaleCohomology.Classical

namespace EtaleCohomology

universe u

/-- Every compatible sequence occurs as the projections of a single
element. No transition map has to be surjective. -/
theorem exists_limit_element_of_sequentialLimit {R : Type*} [Ring R]
    (F : ℕᵒᵖ ⥤ ModuleCat.{u} R) [HasLimit F] [PreservesLimit F (forget _)]
    (y : sequentialLimit (fun n => F.obj (op n))
      (fun n => (F.map (homOfLE (n.le_add_right 1)).op).hom.toAddMonoidHom)) :
    ∃ x : ToType (limit F), ∀ n, limit.π F (op n) x = y.val n := by
  have hy (n m : ℕ) (h : n ≤ m) : F.map (homOfLE h).op (y.val m) = y.val n := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [show (homOfLE (le_refl n)).op = 𝟙 _ from Subsingleton.elim _ _, F.map_id]
      rfl
    | succ m h ih =>
      rw [show (homOfLE (Nat.le.step h)).op =
        (homOfLE (m.le_add_right 1)).op ≫ (homOfLE h).op from Subsingleton.elim _ _, F.map_comp]
      exact (congrArg (fun z => F.map (homOfLE h).op z) (y.property m)).trans ih
  let s : (F ⋙ forget _).sections := ⟨fun i => y.val i.unop, by
    intro i j f
    have he : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
    exact he.symm ▸ hy j.unop i.unop (leOfHom f.unop)⟩
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget _) (limit.isLimit F))
  exact ⟨e.symm s, fun n => congrFun (congrArg Subtype.val (e.apply_symm_apply s)) (op n)⟩

end EtaleCohomology
