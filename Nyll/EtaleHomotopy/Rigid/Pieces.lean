/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Basic
public import Nyll.EtaleHomotopy.Rigid.Component
public import Nyll.SchemeTheory.Morphisms.SigmaPullback

/-!
# Rigid coverings as disjoint unions

A connected summand of a scheme coproduct is the entire connected
component of each of its points. A family of pointed, connected,
separated étale neighborhoods therefore gives a rigid cover. Conversely,
over locally noetherian bases the marked components exhibit every rigid
cover as such a coproduct.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

section Coproduct

variable {J : Type u} (A : J → Scheme.{u})

/-- Each summand of a coproduct of schemes has open and closed image. -/
theorem isClopen_range_sigmaι (i : J) : IsClopen (Set.range (Sigma.ι A i)) :=
  ⟨(Scheme.isClopen_preimage_sigmaInj_and_existsUnique_lift_of_hom_sigma
    A (𝟙 (∐ A))).1 i, (Sigma.ι A i).isOpenEmbedding.isOpen_range⟩

/-- A connected summand is the full component through each of its points. -/
theorem range_sigmaι_eq_component (i : J) [PreconnectedSpace (A i)] (x : A i) :
    Set.range (Sigma.ι A i) = connectedComponent (Sigma.ι A i x) :=
  Set.Subset.antisymm
    ((isPreconnected_range (Sigma.ι A i).continuous).subset_connectedComponent ⟨x, rfl⟩)
    ((isClopen_range_sigmaι A i).connectedComponent_subset ⟨x, rfl⟩)

/-- A point in each connected summand indexes the connected components of
the coproduct. -/
theorem bijective_components_sigma [∀ i, PreconnectedSpace (A i)] (x : ∀ i, A i) :
    Function.Bijective fun i => ConnectedComponents.mk (Sigma.ι A i (x i)) := by
  constructor
  · intro i j hij
    have h := ConnectedComponents.coe_eq_coe'.mp hij
    rw [← range_sigmaι_eq_component A j (x j)] at h
    obtain ⟨y, hy⟩ := h
    exact congrArg Sigma.fst ((sigmaι_eq_iff A i j (x i) y).mp hy.symm)
  · intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective z
    rw [sigmaMk_mk]
    refine ⟨i, Eq.symm (ConnectedComponents.coe_eq_coe'.mpr ?_)⟩
    rw [← range_sigmaι_eq_component A i (x i)]
    exact ⟨y, rfl⟩

end Coproduct

variable {P : PointFamily.{u}} {U X : Scheme.{u}} {p : U ⟶ X}

/-- Assemble the connected pointed neighborhoods of Definition 4.2 into
a single rigid covering of the base. -/
def RigidCover.ofPieces (A : P.Point X → Scheme.{u}) [∀ x, ConnectedSpace (A x)]
    (f : ∀ x, A x ⟶ X) [∀ x, Etale (f x)] [∀ x, IsSeparated (f x)]
    (s : ∀ x : P.Point X, P.spec x.1 ⟶ A x) (hs : ∀ x, s x ≫ f x = x.2) :
    RigidCover P (Sigma.desc f) where
  etale := by
    have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource @Etale RingHom.Etale
        Etale.instHasRingHomPropertyEtale
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ => inferInstance
  separated := isSeparated_sigmaDesc_of_forall_isSeparated A f fun _ => inferInstance
  lift {i} x := s ⟨i, x⟩ ≫ Sigma.ι A ⟨i, x⟩
  lift_comp {i} x := by
    rw [Category.assoc, Sigma.ι_comp_desc, hs]
  bijective := bijective_components_sigma A fun x => s x (P.pt x.1)

/-- A family meeting each component exactly once gives a decomposition
as the coproduct of the connected opens through those points. -/
theorem isColimit_components [IsLocallyNoetherian U] {J : Type u}
    (m : J → U) (hm : Function.Bijective fun j => ConnectedComponents.mk (m j)) :
    Nonempty (IsColimit (Cofan.mk U fun j => (componentOpen (m j)).ι)) := by
  apply Scheme.Opens.nonempty_isColimit_of_disjoint_iSup_eq_top
  · intro i j hij
    apply TopologicalSpace.Opens.coe_disjoint.mp
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hm.injective
      ((mem_componentOpen_iff.mp hi).symm.trans (mem_componentOpen_iff.mp hj)))
  · apply top_le_iff.mp
    intro x _
    obtain ⟨j, hj⟩ := hm.surjective (ConnectedComponents.mk x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, mem_componentOpen_iff.mpr hj.symm⟩

namespace RigidCover

/-- A rigid cover of a locally noetherian base is locally noetherian. -/
theorem isLocallyNoetherian (a : RigidCover P p) [IsLocallyNoetherian X] :
    IsLocallyNoetherian U := by
  have := a.etale
  exact LocallyOfFiniteType.isLocallyNoetherian p

variable [IsLocallyNoetherian X]

/-- The connected open through the distinguished lift of a geometric point. -/
def component (a : RigidCover P p) (x : P.Point X) : U.Opens :=
  have := a.isLocallyNoetherian
  componentOpen (P.image (a.marked x))

/-- The disjoint union of the marked components is the given covering. -/
theorem isColimit (a : RigidCover P p) :
    Nonempty (IsColimit (Cofan.mk U fun x => (a.component x).ι)) := by
  have := a.isLocallyNoetherian
  exact isColimit_components (fun x => P.image (a.marked x)) a.bijective

end RigidCover

end EtaleHomotopy
