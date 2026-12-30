/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Nyll.SchemeTheory.FunctionFields.Functoriality
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Comparing fibers under base change

An isomorphism of bases induces an isomorphism of the actual fibers. A local base change inducing
an isomorphism on residue fields also preserves the closed fiber. The comparisons retain the
projections to the original schemes.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

variable {X S T : Scheme.{u}}

/-- The actual fibers are isomorphic through the same base and residue-field maps. -/
def fiberBaseIso (f : X ⟶ S) (e : S ≅ T) (s : S) :
    f.fiber s ≅ (f ≫ e.hom).fiber (e.hom s) := by
  let m := pullback.map f (S.fromSpecResidueField s)
    (f ≫ e.hom) (T.fromSpecResidueField (e.hom s))
    (𝟙 X) (Spec.map (e.hom.residueFieldMap s)) e.hom
    (Category.id_comp _).symm
    (e.hom.SpecMap_residueFieldMap_fromSpecResidueField s).symm
  let hm : IsIso m := pullback.map_isIso f (S.fromSpecResidueField s)
    (f ≫ e.hom) (T.fromSpecResidueField (e.hom s))
    (𝟙 X) (Spec.map (e.hom.residueFieldMap s)) e.hom _ _
  exact @asIso _ _ _ _ m hm

/-- The comparison retains the actual embedding of the fiber into the original scheme. -/
theorem fiberBaseIso_hom_fiberι (f : X ⟶ S) (e : S ≅ T) (s : S) :
    (fiberBaseIso f e s).hom ≫ (f ≫ e.hom).fiberι (e.hom s) = f.fiberι s := by
  dsimp only [fiberBaseIso, asIso, fiberι, pullback.map]
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The comparison commutes with the actual map to the residue-field spectrum. -/
theorem fiberBaseIso_hom_fiberToSpecResidueField
    (f : X ⟶ S) (e : S ≅ T) (s : S) :
    (fiberBaseIso f e s).hom ≫ (f ≫ e.hom).fiberToSpecResidueField (e.hom s) =
      f.fiberToSpecResidueField s ≫ Spec.map (e.hom.residueFieldMap s) := by
  dsimp only [fiberBaseIso, asIso, fiberToSpecResidueField, pullback.map]
  exact pullback.lift_snd _ _ _

/-- Every isomorphism-invariant morphism property transfers along these actual fiber maps. -/
theorem fiberToSpecResidueField_property_comp_iso_iff
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (f : X ⟶ S) (e : S ≅ T) (s : S) :
    P (f.fiberToSpecResidueField s) ↔
      P ((f ≫ e.hom).fiberToSpecResidueField (e.hom s)) := by
  calc
    P (f.fiberToSpecResidueField s) ↔
        P (f.fiberToSpecResidueField s ≫ Spec.map (e.hom.residueFieldMap s)) :=
      (P.cancel_right_of_respectsIso _ _).symm
    _ ↔ P ((fiberBaseIso f e s).hom ≫
        (f ≫ e.hom).fiberToSpecResidueField (e.hom s)) := by
      rw [fiberBaseIso_hom_fiberToSpecResidueField]
    _ ↔ P ((f ≫ e.hom).fiberToSpecResidueField (e.hom s)) :=
      P.cancel_left_of_respectsIso _ _

/-- The generic fiber condition is unchanged by an isomorphism of the actual integral bases. -/
theorem geometricallyIntegral_genericFiber_comp_iso_iff
    [IrreducibleSpace S] [IrreducibleSpace T] (f : X ⟶ S) (e : S ≅ T) :
    GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint S)) ↔
      GeometricallyIntegral ((f ≫ e.hom).fiberToSpecResidueField (genericPoint T)) := by
  rw [← e.hom.map_genericPoint_of_denseRange e.hom.homeomorph.surjective.denseRange]
  let : MorphismProperty.RespectsIso
      (@GeometricallyIntegral : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact fiberToSpecResidueField_property_comp_iso_iff
    (@GeometricallyIntegral : MorphismProperty Scheme.{u}) f e (genericPoint S)

/-- Density of a component map is unchanged by an isomorphism of its arithmetic base. -/
theorem denseRange_comp_iso_iff (f : X ⟶ S) (e : S ≅ T) :
    DenseRange (f ≫ e.hom) ↔ DenseRange f := by
  constructor
  · intro h
    have h' := e.inv.homeomorph.surjective.denseRange.comp h e.inv.continuous
    change DenseRange (fun x => e.inv (e.hom (f x))) at h'
    simpa only [Scheme.hom_inv_apply] using h'
  · intro h
    exact e.hom.homeomorph.surjective.denseRange.comp h e.hom.continuous

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- A base change along a local map inducing an isomorphism on residue fields
preserves the closed fiber and its projection to the original scheme. -/
theorem exists_iso_pullback_residue_of_iso_pullback
    {A A₁ : Type u} [CommRing A] [IsLocalRing A] [CommRing A₁] [IsLocalRing A₁]
    (ι₁ : A₁ →+* A) [IsLocalHom ι₁] (hres₁ : Function.Surjective ((IsLocalRing.residue A).comp ι₁))
    {X X₁ : Scheme.{u}} (toBase : X ⟶ Spec (CommRingCat.of A)) (f₁ : X₁ ⟶ Spec (CommRingCat.of A₁))
    (e₁ : X ≅ pullback f₁ (Spec.map (CommRingCat.ofHom ι₁)))
    (he₁ : e₁.hom ≫ pullback.snd f₁ (Spec.map (CommRingCat.ofHom ι₁)) = toBase) :
    ∃ ρ : pullback toBase (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) ≅
        pullback f₁ (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A₁))),
      ρ.hom ≫ pullback.fst f₁ (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A₁))) =
        pullback.fst toBase (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) ≫
          e₁.hom ≫ pullback.fst f₁ (Spec.map (CommRingCat.ofHom ι₁)) := by
  let kMap := IsLocalRing.ResidueField.map ι₁
  have hres : Function.Surjective (kMap.comp (IsLocalRing.residue A₁)) := by
    dsimp only [kMap]
    rwa [IsLocalRing.ResidueField.map_comp_residue]
  rw [RingHom.coe_comp] at hres
  have : IsIso (CommRingCat.ofHom kMap) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨kMap.injective, Function.Surjective.of_comp hres⟩
  let i := Spec.map (CommRingCat.ofHom ι₁)
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let r₁ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A₁))
  let k := Spec.map (CommRingCat.ofHom kMap)
  have : IsIso k := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom kMap)))
  have hκ : r ≫ i = k ≫ r₁ := by
    dsimp only [r, i, k, r₁, kMap]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      IsLocalRing.ResidueField.map_comp_residue]
  have hX : IsPullback (e₁.hom ≫ pullback.fst f₁ i) toBase f₁ i :=
    IsPullback.of_iso_pullback
      ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he₁]⟩ e₁ rfl he₁
  have h := (IsPullback.of_hasPullback toBase r).paste_horiz hX
  have hP : IsPullback (pullback.fst toBase r ≫ e₁.hom ≫ pullback.fst f₁ i)
      (pullback.snd toBase r ≫ k) f₁ r₁ :=
    h.of_iso (Iso.refl _) (Iso.refl _) (asIso k) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, asIso_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simpa only [Iso.refl_hom, asIso_hom, Category.comp_id] using hκ)
  exact ⟨hP.isoPullback, hP.isoPullback_hom_fst⟩

end AlgebraicGeometry
