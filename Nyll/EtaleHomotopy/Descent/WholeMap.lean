/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.WholeZero
public import Nyll.EtaleHomotopy.Site.EtalePullback

/-!
# Pullback on global sections from the unit on whole levels

The adjunction unit on a sheaf gives a map of alternating cochains.
When it is a quasi-isomorphism in degree zero, the inverse image functor
gives a bijection on maps out of any constant sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {X Y : SimplicialObject Scheme.{u}} {F G : AbelianSheaf X}

/-- The map on sections over whole levels, with arrows reversed. -/
abbrev wholeOpMap (g : F ⟶ G) :
    whole X ⋙ G.obj.rightOp ⟶ whole X ⋙ F.obj.rightOp :=
  Functor.whiskerLeft (whole X) g.hom.rightOp

/-- The alternating cochain map of a morphism of sheaves. -/
def wholeCochainsMap (g : F ⟶ G) : wholeCochains F.obj ⟶ wholeCochains G.obj :=
  (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map (wholeOpMap g)).op

/-- On degree-zero classes the map is postcomposition with the sheaf morphism. -/
theorem wholeCochainsHomEquiv_naturality {R : Ab.{u + 1}}
    (a : (constantSheaf (etaleTopology X) _).obj R ⟶ F) (g : F ⟶ G) :
    wholeCochainsHomEquiv R G (a ≫ g) =
      wholeCochainsHomEquiv R F a ≫ HomologicalComplex.homologyMap (wholeCochainsMap g) 0 := by
  let K := wholeCochains G.obj
  apply (cancel_mono (K.isoHomologyπ₀.inv ≫ K.iCycles 0)).mp
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality_assoc,
    HomologicalComplex.cyclesMap_i]
  let b := sheafificationAdjunction (etaleTopology X) Ab.{u + 1}
  let P := (Functor.const (EtaleOpen X)ᵒᵖ).obj R
  change Sections.vertexClass G.obj (b.homEquiv P G (a ≫ g)) ≫ _ =
    Sections.vertexClass F.obj (b.homEquiv P F a) ≫ _ ≫ _ ≫ _
  rw [Sections.vertexClass_ι, ← Category.assoc (wholeCochains F.obj).isoHomologyπ₀.inv,
    ← Category.assoc (Sections.vertexClass F.obj _), Sections.vertexClass_ι,
    Adjunction.homEquiv_naturality_right]
  rfl

variable (f : Y ⟶ X) (F) (R : Ab.{u + 1})

/-- A criterion for bijectivity of inverse image on maps from constant sheaves. -/
theorem inverseImage_bijective_of_unit_zero
    (h : QuasiIsoAt (wholeCochainsMap ((siteAdjunction f _).unit.app F)) 0) :
    Function.Bijective (fun a : (constantSheaf (etaleTopology X) _).obj R ⟶ F ↦
      (inverseImage f).map a) := by
  let S := (constantSheaf (etaleTopology X) _).obj R
  let L := inverseImage f
  let A := siteAdjunction f Ab.{u + 1}
  let η := A.unit.app F
  let e := (A.homEquiv S (L.obj F)).trans (wholeCochainsHomEquiv R _)
  let t := HomologicalComplex.homologyMap (wholeCochainsMap η) 0
  have : IsIso t := (quasiIsoAt_iff_isIso_homologyMap _ _).mp h
  let d := (wholeCochainsHomEquiv R F).trans (Iso.homCongr (Iso.refl R) (asIso t))
  have eq : (fun a : S ⟶ F ↦ L.map a) = e.symm ∘ d := by
    funext a
    apply e.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    change wholeCochainsHomEquiv R _ (A.homEquiv _ _ (L.map a)) = 𝟙 R ≫ _ ≫ t
    rw [Category.id_comp]
    have he : A.homEquiv S (L.obj F) (L.map a) = a ≫ η := by
      exact (A.unit.naturality a).symm
    rw [he, wholeCochainsHomEquiv_naturality]
    rfl
  rw [eq]
  exact e.symm.bijective.comp d.bijective

end EtaleHomotopy
