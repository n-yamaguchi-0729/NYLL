/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Rigidification

/-!
# When rigidification is a clopen immersion

A rigidification selects whole connected components. If distinct marked
points select distinct components, it is the inclusion of their union.
This applies in particular to rigid products and limits.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover.IsRigidification

variable {P : PointFamily.{u}} {U V X T : Scheme.{u}} [IsLocallyNoetherian X]
  {r : U ⟶ X} {p : V ⟶ X} {l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ V)}
  {a : RigidCover P r} {g : U ⟶ V}

/-- Distinct selected components make the rigidification an open immersion. -/
theorem isOpenImmersion (h : IsRigidification p l a g)
    (hi : Function.Injective (fun x : P.Point X =>
      ConnectedComponents.mk (l x.2 (P.pt x.1)))) : IsOpenImmersion g := by
  let A (x : P.Point X) : Scheme.{u} := a.component x
  let j (x : P.Point X) : A x ⟶ U := (a.component x).ι
  have : IsIso (Sigma.desc j) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk U j)).mp a.isColimit
  have ho (x : P.Point X) : IsOpenImmersion (j x ≫ g) := h.open_immersion x
  have he : Sigma.desc j ≫ g = Sigma.desc (fun x => j x ≫ g) := by
    apply Sigma.hom_ext
    intro x
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  rw [← MorphismProperty.cancel_left_of_respectsIso
    (P := @IsOpenImmersion) (Sigma.desc j) g, he]
  apply isOpenImmersion_sigmaDesc
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro v hv hw
  change v ∈ Set.range ((a.component x).ι ≫ g) at hv
  change v ∈ Set.range ((a.component y).ι ≫ g) at hw
  rw [h.range] at hv hw
  exact hxy (hi ((ConnectedComponents.coe_eq_coe'.mpr hv).symm.trans
    (ConnectedComponents.coe_eq_coe'.mpr hw)))

/-- The image of a rigidification contains every component that it meets. -/
theorem component_subset_range (h : IsRigidification p l a g) {v : V}
    (hv : v ∈ Set.range g) : connectedComponent v ⊆ Set.range g := by
  obtain ⟨u, rfl⟩ := hv
  obtain ⟨x, hx⟩ := a.bijective.surjective (ConnectedComponents.mk u)
  have hu : u ∈ Set.range (a.component x).ι := by
    rw [Scheme.Opens.range_ι]
    exact ConnectedComponents.coe_eq_coe'.mp hx.symm
  have hv' : g u ∈ connectedComponent (l x.2 (P.pt x.1)) := by
    rw [← h.range]
    obtain ⟨t, rfl⟩ := hu
    exact ⟨t, rfl⟩
  rw [← connectedComponent_eq hv', ← h.range]
  exact Set.range_comp_subset_range (a.component x).ι g

/-- When the target is locally noetherian, a rigidification has closed image. -/
theorem isClosed_range [IsLocallyNoetherian V] (h : IsRigidification p l a g) :
    IsClosed (Set.range g) := by
  have := locallyConnectedSpace_of_isLocallyNoetherian V
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v hv
  refine ⟨connectedComponent v, ?_, isOpen_connectedComponent, mem_connectedComponent⟩
  intro y hy hm
  exact hv (h.component_subset_range hm (connectedComponent_eq_iff_mem.mp
    (connectedComponent_eq hy)))

/-- If no component is repeated, rigidification is also a closed immersion. -/
theorem isClosedImmersion [IsLocallyNoetherian V] (h : IsRigidification p l a g)
    (hi : Function.Injective (fun x : P.Point X =>
      ConnectedComponents.mk (l x.2 (P.pt x.1)))) : IsClosedImmersion g := by
  have := h.isOpenImmersion hi
  exact IsClosedImmersion.of_isPreimmersion g h.isClosed_range

end RigidCover.IsRigidification

end EtaleHomotopy
