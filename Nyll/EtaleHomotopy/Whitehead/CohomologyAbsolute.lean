/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyModel

/-!
# Absolute cohomology on strict refinements

For a cohomological equivalence, kernels and cokernels of the maps on
absolute cohomology vanish after refinement, element by element. The
coefficient system is pulled back from the target of the original graph.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open LocalSystem LocalSystem.Homotopy

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}

/-- The underlying square of simplicial sets of a strict refinement. -/
theorem Refinement.incSquare {r s : Stage f} (d : Refinement s r) :
    CommSq d.src.right s.inc.right r.inc.right d.tgt.right :=
  ⟨congrArg (fun k ↦ k.right) d.strict.symm⟩

variable (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f)
  (L : LocalSystem r.B.right Ab.{u}) (q : ℕ)

include h in
/-- A class of the ambient space restricting to zero is killed by a refinement. -/
theorem exists_absolute_kill (x : L.cohomology q) (hx : L.pullCohomology q r.inc.right x = 0) :
    ∃ (s : Stage f) (d : Refinement s r), L.pullCohomology q d.tgt.right x = 0 := by
  let b : BasedClass (L.fiber (baseVertex r.B)) q r.B := ⟨L, Iso.refl _, 0⟩
  let m := (Model.mk r.B inferInstance rfl b).pullback r.targetIso.hom
    (Q.diagram.obj r.j).property
  have hm : m.includeValue 0 = markedValue r.targetIso b 0 := Model.pullback_zero _ _ _
  have he : action r.a.hom (markedValue r.targetIso b x) =
      action r.a.hom (markedValue r.targetIso b 0) := by
    refine (markedValue_naturality _ _ _ _ r.inclusion_square b x).trans ?_
    exact (congrArg (markedValue r.sourceIso (b.pull r.inc)) hx).trans
      (markedValue_zero_naturality _ _ _ _ r.inclusion_square b).symm
  obtain ⟨s, d, hd⟩ := r.exists_stage_total_kill h m _ _
    ((erase_markedValue _ b x).trans hm.symm) ((erase_markedValue _ b 0).trans hm.symm) he
  refine ⟨s, d, markedValue_injective s.targetIso (b.pull d.tgt) ?_⟩
  exact (markedValue_naturality _ _ _ _ d.target_naturality b x).symm.trans
    (hd.trans (markedValue_zero_naturality _ _ _ _ d.target_naturality b))

include h in
/-- A class on the subspace extends to the ambient space after a refinement. -/
theorem exists_absolute_lift (y : (L.pullback r.inc.right).cohomology q) :
    ∃ (s : Stage f) (d : Refinement s r) (x : (L.pullback d.tgt.right).cohomology q),
      (L.pullback d.tgt.right).pullCohomology q s.inc.right x =
        L.relativeBoundaryPull d.incSquare q y := by
  let b : BasedClass (L.fiber (baseVertex r.B)) q r.B := ⟨L, Iso.refl _, 0⟩
  let m := (Model.mk r.B inferInstance rfl b).pullback r.targetIso.hom
    (Q.diagram.obj r.j).property
  have hm : m.includeValue 0 = markedValue r.targetIso b 0 := Model.pullback_zero _ _ _
  obtain ⟨s, d, v, hv, he⟩ := r.exists_stage_total_lift h m
    (markedValue r.sourceIso (b.pull r.inc) y)
    ((erase_markedValue _ _ _).trans ((markedValue_zero_naturality _ _ _ _
      r.inclusion_square b).symm.trans (congrArg (action r.a.hom) hm.symm)))
  obtain ⟨x, hx⟩ := exists_markedValue s.targetIso (b.pull d.tgt) v
    (hv.trans ((congrArg (action (Q.diagram.map d.right).hom) hm).trans
      (markedValue_zero_naturality _ _ _ _ d.target_naturality b)))
  refine ⟨s, d, x, markedValue_injective s.sourceIso ((b.pull d.tgt).pull s.inc) ?_⟩
  refine (markedValue_naturality _ _ _ _ s.inclusion_square (b.pull d.tgt) x).symm.trans ?_
  refine (congrArg (action s.a.hom) hx).trans (he.trans ?_)
  refine (markedValue_naturality _ _ _ _ d.source_naturality (b.pull r.inc) y).trans ?_
  exact (markedValue_pullAlong s.sourceIso _ _ b d.strict.symm y).trans
    (markedValue_pull_comp s.sourceIso s.inc d.tgt b _)

end EtaleHomotopy.Whitehead.Stage
