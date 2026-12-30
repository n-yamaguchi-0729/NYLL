/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.FiberProperties

/-!
# A scheme model over the specified field

The genus condition of Tag 0E82 presents the fiber over each field-valued
point. Take the point defined by the given base identification. Its map
is an isomorphism, so the presentation of the fiber also represents the
total presheaf, with no twist by an automorphism of the field.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry

universe u

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
  {k : Type u} [Field k] {g : ℕ}

private theorem model_square (hk : B.Contains (Spec (.of k))) (F : CurveFamily B hZ)
    (hF : IsSmoothH0FamilyOfFibreGenus B hZ g F)
    (hb : F.base = integerSiteObject B hZ hk) :
    ∃ (X : Scheme.{u}) (hX : B.Contains X) (v : integerSiteObject B hZ hX ⟶
      integerSiteObject B hZ hk) (q : yoneda.obj (integerSiteObject B hZ hX) ⟶ F.total.obj),
      IsPullback q (yoneda.map v) F.toBase.hom (yoneda.map (eqToHom hb.symm)) ∧
        genus ((BigFppfOver.toScheme B integerBase hZ).map v) = g := by
  let p : Space.FieldValuedPoint B integerBase hZ (schemeSpace F.base).obj :=
    ⟨k, hk, specULiftZIsTerminal.from _, eqToHom hb.symm⟩
  obtain ⟨V, v, q, hq, hg⟩ := hF.2 p
  have he : yonedaEquiv.symm p.value = yoneda.map (eqToHom hb.symm) :=
    yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map _).symm
  rw [he] at hq
  obtain ⟨⟨X, hX⟩, ⟨⟨⟩⟩, fX⟩ := V
  obtain rfl : fX = ObjectProperty.homMk (specULiftZIsTerminal.from _) :=
    ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _)
  exact ⟨X, hX, v, q, hq, hg⟩

private theorem represented_of_square {C : Type*} [Category.{u} C]
    {A U V : C} {P : Cᵒᵖ ⥤ Type u} (r : P ⟶ yoneda.obj U) (v : V ⟶ A)
    (h : U = A) (q : yoneda.obj V ⟶ P)
    (hq : IsPullback q (yoneda.map v) r (yoneda.map (eqToHom h.symm))) :
    ∃ α : P ≅ yoneda.obj V, α.hom ≫ yoneda.map v = r ≫ yoneda.map (eqToHom h) := by
  subst U
  simp only [eqToHom_refl, yoneda.map_id] at hq ⊢
  have : IsIso q := hq.isIso_fst_of_isIso
  refine ⟨(asIso q).symm, ?_⟩
  change inv q ≫ yoneda.map v = _
  apply (cancel_epi q).mp
  rw [IsIso.hom_inv_id_assoc, Category.comp_id, hq.w, Category.comp_id]

/-- The scheme model, its geometric properties, and its specified base map. -/
theorem exists_field_model (hk : B.Contains (Spec (.of k))) (F : CurveFamily B hZ)
    (hF : IsSmoothH0FamilyOfFibreGenus B hZ g F)
    (hb : F.base = integerSiteObject B hZ hk) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (hX : B.Contains X)
      (α : F.total.obj ≅ yoneda.obj (integerSiteObject B hZ hX)),
      α.hom ≫ yoneda.map (integerSiteMap B hZ hX hk f) = F.toBase.hom ≫ yoneda.map (eqToHom hb) ∧
      IsProper f ∧ Smooth f ∧ IsCurve k f ∧ genus f = g := by
  obtain ⟨X, hX, v, q, hq, hg⟩ := model_square hk F hF hb
  obtain ⟨hp, hs, hc⟩ := fiber_properties hF.1 hq
  obtain ⟨α, hα⟩ := represented_of_square F.toBase.hom v hb q hq
  let f : X ⟶ Spec (.of k) := (BigFppfOver.toScheme B integerBase hZ).map v
  have hv : integerSiteMap B hZ hX hk f = v :=
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ rfl)
  refine ⟨X, f, hX, α, ?_, hp, hs, hc, hg⟩
  rw [hv]
  exact hα

end Nyll.ModuliOfCurves
