/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Copies

/-!
# Attaching a family of cells

The neighborhood deformation retraction of a single attaching map
extends to any disjoint union of copies. We transport it through the
canonical homeomorphism for the realization of a simplicial coproduct.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Cell

variable (I : Type u) {A B : SSet.{u}} (f : A ⟶ B)

/-- A point belongs to the attached subspace precisely when it does so in its copy. -/
theorem copy_range (x : |sum I B|) :
    x ∈ Set.range (SSet.toTop.map (sumMap I f)) ↔
      ((realizedIso I B).hom x).2 ∈ Set.range (SSet.toTop.map f) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨((realizedIso I A).hom y).2, ?_⟩
    exact congrArg Prod.snd (ConcreteCategory.congr_hom (realizedIso_naturality I f).symm y)
  · rintro ⟨a, ha⟩
    let y := ((realizedIso I B).hom x).1
    refine ⟨(realizedIso I A).inv (y, a), (TopCat.homeoOfIso (realizedIso I B)).injective ?_⟩
    have e := ConcreteCategory.congr_hom (realizedIso_naturality I f)
      ((realizedIso I A).inv (y, a))
    refine e.trans ?_
    change copiesMap I (SSet.toTop.map f) (TopCat.homeoOfIso (realizedIso I A)
      ((TopCat.homeoOfIso (realizedIso I A)).symm (y, a))) = _
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext rfl ha

variable (H : NeighborhoodDeformation (SSet.toTop.map f))

include H in
/-- Realization of the coproduct of these inclusions is a closed embedding. -/
theorem copies_closed : IsClosedEmbedding (SSet.toTop.map (sumMap I f)) := by
  have e : SSet.toTop.map (sumMap I f) =
      (realizedIso I A).hom ≫ copiesMap I (SSet.toTop.map f) ≫ (realizedIso I B).inv := by
    rw [← Category.assoc, ← realizedIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  exact (TopCat.homeoOfIso (realizedIso I B)).symm.isClosedEmbedding.comp
    ((IsClosedEmbedding.id.prodMap H.closed).comp
      (TopCat.homeoOfIso (realizedIso I A)).isClosedEmbedding)

/-- The open set obtained by taking the given neighborhood on every copy. -/
def copiesOpen : Set |sum I B| := (realizedIso I B).hom ⁻¹' (Prod.snd ⁻¹' H.U)

/-- Forget the index of a point of the repeated neighborhood. -/
def project : C(copiesOpen I f H, H.U) :=
  ⟨fun x ↦ ⟨((realizedIso I B).hom x.val).2, x.property⟩,
    (continuous_snd.comp ((realizedIso I B).hom.hom.continuous.comp
      continuous_subtypeVal)).subtype_mk _⟩

/-- The coordinate expression for the deformation within a copy. -/
def copiesPath : C(copiesOpen I f H × unitInterval, copies I |B|) where
  toFun z :=
    (((realizedIso I B).hom z.1.val).1, (H.deformation.paths (project I f H z.1) z.2).val)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp ((realizedIso I B).hom.hom.continuous.comp
        (continuous_subtypeVal.comp continuous_fst))
    · exact continuous_subtypeVal.comp (H.deformation.paths.hom.uncurry.continuous.comp
        (((project I f H).continuous.comp continuous_fst).prodMk continuous_snd))

/-- Deform a point within its own copy of the neighborhood. -/
def deformCopies : C(copiesOpen I f H × unitInterval, copiesOpen I f H) := by
  let p := copiesPath I f H
  let e := TopCat.homeoOfIso (realizedIso I B)
  have hp (z) : e.symm (p z) ∈ copiesOpen I f H := by
    change (e (e.symm (p z))).2 ∈ H.U
    rw [Homeomorph.apply_symm_apply]
    exact (H.deformation.paths (project I f H z.1) z.2).property
  exact ⟨fun z ↦ ⟨e.symm (p z), hp z⟩, (e.symm.continuous.comp p.continuous).subtype_mk _⟩

/-- The deformation preserves the index and deforms the second coordinate. -/
theorem deformCopies_coord (x : copiesOpen I f H) (s : unitInterval) :
    (realizedIso I B).hom (deformCopies I f H (x, s)).val =
      (((realizedIso I B).hom x.val).1, (H.deformation.paths (project I f H x) s).val) :=
  (TopCat.homeoOfIso (realizedIso I B)).apply_symm_apply _

/-- The realized coproduct of any number of these inclusions is again
a closed embedding with a neighborhood deformation retraction. -/
def copiesNeighborhood : NeighborhoodDeformation (SSet.toTop.map (sumMap I f)) := by
  have ho : IsOpen (copiesOpen I f H) :=
    (H.isOpen.preimage continuous_snd).preimage (realizedIso I B).hom.hom.continuous
  have hu : Set.range (SSet.toTop.map (sumMap I f)) ⊆ copiesOpen I f H :=
    fun x hx ↦ H.contains ((copy_range I f x).mp hx)
  refine NeighborhoodDeformation.ofPaths (copies_closed I f H) _ ho hu
    (deformCopies I f H).curry ?_ ?_ ?_
  · intro x
    rw [copy_range]
    change ((realizedIso I B).hom (deformCopies I f H (x, 0)).val).2 ∈ _
    rw [deformCopies_coord, H.deformation.zero]
    exact ⟨_, rfl⟩
  · intro x
    apply Subtype.ext
    apply (TopCat.homeoOfIso (realizedIso I B)).injective
    refine (deformCopies_coord I f H x 1).trans ?_
    rw [H.deformation.one]
    rfl
  · intro x hx s
    obtain ⟨a, ha⟩ := (copy_range I f x.val).mp hx
    have e : project I f H x = Excision.Space.into _ H.contains a := Subtype.ext ha.symm
    have e' : H.deformation.paths (project I f H x) s = project I f H x := by
      rw [e, H.deformation.fixed]
    apply Subtype.ext
    apply (TopCat.homeoOfIso (realizedIso I B)).injective
    refine (deformCopies_coord I f H x s).trans ?_
    rw [e']
    rfl

end EtaleHomotopy.Cell
