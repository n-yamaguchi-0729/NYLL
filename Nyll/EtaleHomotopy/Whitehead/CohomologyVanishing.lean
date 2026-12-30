/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyAbsolute
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeVanishing
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderNaturality

/-!
# Vanishing of relative classes after strict refinement

First we annihilate the absolute image of the class, then lift a
boundary preimage. Naturality of the cylinder connecting isomorphism
also gives vanishing with the two ends and the wall prescribed.
-/

@[expose] public section

noncomputable section

open CategoryTheory SemiCartesianMonoidalCategory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open LocalSystem RelativeCylinder

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f)
  (L : LocalSystem r.B.right Ab.{u}) {n : ℕ}

include h

/-- A relative class of positive degree dies at some strict refinement. -/
theorem exists_relative_vanishing (x : L.relativeCohomology r.inc.right (n + 1)) :
    ∃ (s : Stage f) (d : Refinement s r), L.relativeCohomologyPull d.incSquare (n + 1) x = 0 := by
  obtain ⟨s, d, hx⟩ := r.exists_absolute_kill h L (n + 1) (L.relativeToAbsolute r.inc.right
    (n + 1) x) (ConcreteCategory.congr_hom (L.relativeToAbsolute_pullCohomology _ _) x)
  obtain ⟨y, hy⟩ := L.exists_relativeδ_of_pullCohomology_eq_zero d.incSquare x hx
  obtain ⟨t, e, w, hw⟩ := s.exists_absolute_lift h (L.pullback d.tgt.right) n y
  exact ⟨t, e.comp d,
    L.relativeCohomologyPull_comp_eq_zero_of_lift d.incSquare e.incSquare x y hy w hw⟩

/-- A relative cylinder class in degree at least two dies at some strict refinement. -/
theorem exists_cylinder_vanishing (x : (L.pullback (fst r.B.right Δ[1])).relativeCohomology
    (side r.inc.right).ι (n + 2)) :
    ∃ (s : Stage f) (d : Refinement s r), (L.pullback (fst r.B.right Δ[1])).relativeCohomologyPull
      (sideSquare d.incSquare) (n + 2) x = 0 := by
  obtain ⟨s, d, hx⟩ := r.exists_relative_vanishing h L
    ((L.relativeCylinderShift r.inc.right (n + 1)).inv x)
  exact ⟨s, d, (L.relativeCylinderShift_pull_eq_zero_iff d.incSquare x).mpr hx⟩

end EtaleHomotopy.Whitehead.Stage
