/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.BasedInverse

/-!
# Singular realization with values in pointed cylinder homotopy classes

A weak equivalence is sent to an isomorphism already in the cylinder
quotient. This gives concrete representatives and a precise equality
test for the morphisms used to form the derived coskeleton tower.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped SSet Simplicial unitInterval

universe u

namespace EtaleHomotopy.Coskeleton

open PointedSSet

variable {X Y : PointedSSet.{u}} (f : |X.right| ⟶ |Y.right|) (hf : CW.EquivMap f.hom)
  (h : SSet.toTop.map X.hom ≫ f = SSet.toTop.map Y.hom)

include hf in
theorem singularMap_left_inverse :
    ∃ (g : |Y.right| ⟶ |X.right|) (_ : CW.EquivMap g.hom)
      (hg : SSet.toTop.map Y.hom ≫ g = SSet.toTop.map X.hom),
      quotient.map (singularMap (X := X) (Y := Y) f h) ≫
        quotient.map (singularMap (X := Y) (Y := X) g hg) = 𝟙 _ := by
  obtain ⟨g, hg, w, H, e⟩ := CW.basedInverse (X := X) (Y := Y) f hf h
  refine ⟨g, hg, w, ?_⟩
  have eq := (singularMapHomotopy (X := X) (Y := X) (Category.comp_id _)
    (by rw [← Category.assoc, h, w]) H e).quotient_eq
  rw [← Functor.map_comp, singularMap_comp, ← eq, singularMap_id, quotient.map_id]

include hf in
theorem isIso_quotient_singularMap :
    IsIso (quotient.map (singularMap (X := X) (Y := Y) f h)) := by
  obtain ⟨g, hg, w, e⟩ := singularMap_left_inverse (X := X) (Y := Y) f hf h
  obtain ⟨k, _, v, a⟩ := singularMap_left_inverse (X := Y) (Y := X) g hg w
  refine ⟨quotient.map (singularMap (X := Y) (Y := X) g w), e, ?_⟩
  have he : quotient.map (singularMap (X := X) (Y := Y) f h) =
      quotient.map (singularMap (X := X) (Y := Y) k v) := by
    rw [← Category.id_comp (quotient.map (singularMap (X := X) (Y := Y) k v)), ← e,
      Category.assoc, a, Category.comp_id]
  rw [he, a]

/-- The singular realization inverts weak equivalences before localization
of its target. -/
theorem singularQuotient_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy (singularRealization ⋙ quotient) := by
  intro A B l hl
  exact isIso_quotient_singularMap (X := A) (Y := B) (SSet.toTop.map l.right) hl
    (by rw [← Functor.map_comp, Under.w])

/-- The simplicial set underlying the chosen object of the localization. -/
abbrev representative (T : HoPointedSSet.{u}) : PointedSSet.{u} :=
  (Localization.Construction.objEquiv pointedWeakEquivalences).symm T

theorem representative_type (T : HoPointedSSet.{u}) :
    pointedHomotopyType.obj (representative T) = T :=
  Localization.Construction.objEquiv_apply_symm_apply _ _

/-- A specific fibrant simplicial set at each stage. -/
abbrev singularModel (T : HoPointedSSet.{u}) : PointedSSet.{u} :=
  singularRealization.obj (representative T)

/-- Identify the lifted functor at one object with the chosen singular model. -/
def singularModelIso (T : HoPointedSSet.{u}) :
    (Localization.lift _ singularQuotient_inverts pointedHomotopyType).obj T ≅
      quotient.obj (singularModel T) :=
  (Localization.lift _ singularQuotient_inverts pointedHomotopyType).mapIso
    (eqToIso (representative_type T).symm) ≪≫
      (Localization.fac _ singularQuotient_inverts pointedHomotopyType).app (representative T)

/-- Singular realization on the homotopy category with a concrete Kan model
as the value on each object. -/
def singularQuotient : HoPointedSSet.{u} ⥤ HomotopyCategory.{u} :=
  (Localization.lift _ singularQuotient_inverts pointedHomotopyType).copyObj
    (fun T ↦ quotient.obj (singularModel T)) singularModelIso

/-- Compatibility with the original singular realization on concrete maps. -/
def singularQuotientIso :
    pointedHomotopyType.{u} ⋙ singularQuotient ≅ singularRealization ⋙ quotient :=
  Functor.isoWhiskerLeft pointedHomotopyType
    ((Localization.lift _ singularQuotient_inverts pointedHomotopyType).isoCopyObj
      (fun T ↦ quotient.obj (singularModel T)) singularModelIso).symm ≪≫
        Localization.fac _ singularQuotient_inverts _

end EtaleHomotopy.Coskeleton
