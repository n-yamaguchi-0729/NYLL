/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Naturality

/-!
# Independence of geometric points on ordinary schemes

The Artin–Mazur comparison is a natural isomorphism on the full
subcategory where the family is sufficient. It canonically compares
two choices of test fields, with a cocycle identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace PointFamily

/-- Locally noetherian schemes seen by the specified family of geometric points. -/
def admissibleScheme (P : PointFamily.{u}) : ObjectProperty Scheme.{u} :=
  fun X => IsLocallyNoetherian X ∧ P.Covers X

/-- The full subcategory where the rigid comparison applies. -/
abbrev SchemeBase (P : PointFamily.{u}) := P.admissibleScheme.FullSubcategory

variable (P : PointFamily.{u})

instance (X : P.SchemeBase) : IsLocallyNoetherian X.obj := X.property.1

/-- The constant simplicial scheme functor on admissible schemes. -/
def constantFunctor : P.SchemeBase ⥤ P.Base where
  obj X := RigidIndex.base X.property.2
  map f := RigidIndex.baseMap _ _ f.hom
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- The comparison natural isomorphism before making any choices for
the geometric points of a particular scheme. -/
def artinMazurNatIso :
    P.constantFunctor ⋙ etaleTopologicalType P ⋙ ProSSet.toProHoSSet ≅
      P.admissibleScheme.ι ⋙ artinMazur :=
  NatIso.ofComponents (fun X => etaleTypeArtinMazurIso X.property.2)
    (fun {X Y} f => etaleTypeArtinMazurIso_naturality X.property.2 Y.property.2 f.hom)

end PointFamily

namespace RigidIndex

variable {P Q R : PointFamily.{u}} {X Y : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- Canonical comparison of two sufficient choices of geometric points in
the pro-homotopy category. -/
def changePoints (c : P.Covers X) (d : Q.Covers X) :
    ProSSet.toProHoSSet.obj (etaleType (base c)) ≅
      ProSSet.toProHoSSet.obj (etaleType (base d)) :=
  etaleTypeArtinMazurIso c ≪≫ (etaleTypeArtinMazurIso d).symm

omit [IsLocallyNoetherian Y] in
@[simp]
theorem changePoints_self (c : P.Covers X) : changePoints c c = Iso.refl _ := by
  apply Iso.ext
  exact (etaleTypeArtinMazurIso c).hom_inv_id

omit [IsLocallyNoetherian Y] in
theorem changePoints_trans (c : P.Covers X) (d : Q.Covers X) (e : R.Covers X) :
    changePoints c d ≪≫ changePoints d e = changePoints c e := by
  apply Iso.ext
  simp only [changePoints, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc]
theorem changePoints_naturality (c : P.Covers X) (d : Q.Covers X)
    (c' : P.Covers Y) (d' : Q.Covers Y) (f : X ⟶ Y) :
    ProSSet.toProHoSSet.map (etaleTypeMap (baseMap c c' f)) ≫ (changePoints c' d').hom =
      (changePoints c d).hom ≫ ProSSet.toProHoSSet.map (etaleTypeMap (baseMap d d' f)) := by
  apply (cancel_mono (etaleTypeArtinMazurIso d').hom).mp
  simp only [changePoints, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, etaleTypeArtinMazurIso_naturality, Iso.inv_hom_id_assoc]

end RigidIndex

end EtaleHomotopy
