/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.List.TFAE
public import Nyll.EtaleHomotopy.Whitehead.GroupCriterion
public import Nyll.EtaleHomotopy.Whitehead.Low.Reduction
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Cocycle
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Solve

/-!
# Whitehead's theorem for connected pointed pro-homotopy types

Friedlander, Theorem 6.2. The fundamental pro-group controls the
extension through triangles. For every higher degree, the obstruction
cocycle and relative vanishing give an extension after refinement.
Applying this to the graph and the relative cylinder gives the two
directions of the mapping test into finite coskeleta.
-/

@[expose] public section

open CategoryTheory

universe w t u

namespace EtaleHomotopy

namespace Whitehead.Obstruction

/-- One step of the relative obstruction argument, in every higher degree. -/
theorem step (Z : TopCat.{u}) (k : ℕ) : Step Z k :=
  step_of_cocycle (cocycle k Z) (fun b b' h ↦ cochain_iff b b' h)

end Whitehead.Obstruction

namespace ProHoPointedSSet

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} (f : P ⟶ Q)

/-- Theorem 6.2, (c) implies (a). -/
theorem weakEquivalence_of_cohomologicalEquivalence (h : CohomologicalEquivalence f) :
    proWeakEquivalences ((Pro.map connectedInclusion).map f) :=
  Whitehead.Stage.weakEquivalence_of_steps h Whitehead.Obstruction.step

/-- Weak equivalence is detected by the fundamental pro-group and
continuous cohomology with every abelian local coefficient system. -/
theorem weakEquivalence_iff_cohomologicalEquivalence :
    proWeakEquivalences ((Pro.map connectedInclusion).map f) ↔ CohomologicalEquivalence f :=
  ⟨cohomologicalEquivalence_of_weakEquivalence f,
    weakEquivalence_of_cohomologicalEquivalence f⟩

/-- The three equivalent conditions of Friedlander's Theorem 6.2, in order. -/
theorem weakEquivalence_tfae :
    List.TFAE [proWeakEquivalences ((Pro.map connectedInclusion).map f),
      HomotopyGroupEquivalence f, CohomologicalEquivalence f] := by
  refine List.tfae_of_forall (b := proWeakEquivalences ((Pro.map connectedInclusion).map f)) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (weakEquivalence_iff_homotopyGroupEquivalence f).symm
  · exact (weakEquivalence_iff_cohomologicalEquivalence f).symm

end ProHoPointedSSet

end EtaleHomotopy
