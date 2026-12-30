/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Criterion
public import Nyll.EtaleHomotopy.Whitehead.ModelDiagonal
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Gauge

/-!
# Extending edge cocycles after strict refinement

Invertibility of the fundamental pro-group gives diagonals on both
sides of a representative. One triangle extends a cocycle, the other
extends a pointed change of frame between two ambient cocycles.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f)
  {G : Type u} [Group G]

include h

theorem exists_edge_extension (c : EdgeCocycle G r.X.right) :
    ∃ (s : Stage f) (d : Refinement s r) (b : EdgeCocycle G s.B.right),
      b.pullback s.inc.right = c.pullback d.src.right := by
  obtain ⟨s, d, m, hl, _⟩ := r.exists_model_diagonal homotopyπ₁Iso h.fundamental
  obtain ⟨e, he⟩ := EdgeCocycle.representation_surjective (baseVertex s.B)
    ((c.representation (baseVertex r.X)).comp m.hom)
  refine ⟨s, d, EdgeCocycle.exists_exact_restriction s.inc.right (e := e) (baseVertex s.X)
    (((e.pullback s.inc.right).representation_eq_iff _ _).mp ?_)⟩
  rw [e.representation_pullback _ (map_baseVertex s.inc),
    c.representation_pullback _ (map_baseVertex d.src)]
  change e.representation (baseVertex s.B) = _ at he
  rw [he]
  exact MonoidHom.ext fun p ↦ congrArg (c.representation (baseVertex r.X))
    (ConcreteCategory.congr_hom hl p)

theorem exists_edge_gauge (c e : EdgeCocycle G r.B.right)
    (he : c.pullback r.inc.right = e.pullback r.inc.right) :
    ∃ (s : Stage f) (d : Refinement s r) (a : s.B.right _⦋0⦌ → G),
      (c.pullback d.tgt.right).Intertwines (e.pullback d.tgt.right) a ∧
        a ∘ s.inc.right.app _ = 1 := by
  obtain ⟨s, d, m, _, hr⟩ := r.exists_model_diagonal homotopyπ₁Iso h.fundamental
  have hr' : (c.pullback d.tgt.right).representation (baseVertex s.B) =
      (e.pullback d.tgt.right).representation (baseVertex s.B) := by
    have he' := congrArg (fun z ↦ EdgeCocycle.representation z (baseVertex r.X)) he
    change (c.pullback r.inc.right).representation _ =
      (e.pullback r.inc.right).representation _ at he'
    rw [c.representation_pullback _ (map_baseVertex r.inc),
      e.representation_pullback _ (map_baseVertex r.inc)] at he'
    rw [c.representation_pullback _ (map_baseVertex d.tgt),
      e.representation_pullback _ (map_baseVertex d.tgt)]
    refine MonoidHom.ext fun p ↦ ?_
    have hmp := ConcreteCategory.congr_hom hr p
    exact (congrArg (c.representation (baseVertex r.B)) hmp.symm).trans
      ((DFunLike.congr_fun he' (m p)).trans (congrArg (e.representation (baseVertex r.B)) hmp))
  obtain ⟨a, ha, heq⟩ := ((c.pullback d.tgt.right).representation_eq_iff _ _).mp hr'
  have hi : (c.pullback d.tgt.right).Intertwines (e.pullback d.tgt.right) a := heq
  refine ⟨s, d, a, hi, ?_⟩
  have hh := hi.pullback s.inc.right
  have hw : s.inc.right ≫ d.tgt.right = d.src.right ≫ r.inc.right :=
    congrArg forgetPointedSSet.map d.strict
  rw [← EdgeCocycle.pullback_comp, ← EdgeCocycle.pullback_comp, hw,
    EdgeCocycle.pullback_comp, EdgeCocycle.pullback_comp e, he] at hh
  exact hh.ext (EdgeCocycle.Intertwines.refl _) (x := baseVertex s.X)
    ((congrArg a (map_baseVertex s.inc)).trans ha)

end EtaleHomotopy.Whitehead.Stage
