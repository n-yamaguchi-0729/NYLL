/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.RelativeAssassinValuationRing

/-!
# Closed fibres under local base change

A local base change inducing an isomorphism on residue fields preserves the closed fibre.
The equality of the corresponding kernels on stalks gives the membership test below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

universe u

private noncomputable def closedPointStalkComparison (A : CommRingCat.{u}) [IsLocalRing A]
    (y : Spec A) (hy : y = closedPoint A) : A ≅ (Spec A).presheaf.stalk y :=
  (stalkClosedPointIso A).symm ≪≫ (Spec A).presheaf.stalkCongr (.of_eq hy.symm)

private theorem closedPointStalkComparison_hom (A : CommRingCat.{u}) [IsLocalRing A]
    (y : Spec A) (hy : y = closedPoint A) :
    (closedPointStalkComparison A y hy).hom =
      (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ y trivial := by
  subst y
  change (stalkClosedPointIso A).inv ≫ (Spec A).presheaf.stalkSpecializes
    (specializes_refl (closedPoint A)) = _
  erw [TopCat.Presheaf.stalkSpecializes_refl, Category.comp_id,
    ← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]

private noncomputable abbrev baseGerm {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (x : X) : CommRingCat.of A ⟶ X.presheaf.stalk x :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial

private theorem map_maximalIdeal_baseGerm {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (x : X) (hx : f x = closedPoint A) :
    Ideal.map (baseGerm f x).hom (maximalIdeal A) = f.stalkFibreIdeal x := by
  let e := closedPointStalkComparison (CommRingCat.of A) (f x) hx
  have h : baseGerm f x = e.hom ≫ f.stalkMap x := by
    simp only [baseGerm, show e.hom = _ from closedPointStalkComparison_hom _ _ _,
      Category.assoc]
    erw [Scheme.Hom.germ_stalkMap]
    rfl
  erw [h, CommRingCat.hom_comp, ← Ideal.map_map, ← e.commRingCatIsoToRingEquiv_toRingHom,
    IsLocalRing.map_ringEquiv_maximalIdeal, Scheme.Hom.stalkFibreIdeal]

private theorem stalkCongr_mem_closedFibreIdeal_iff {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) {x y : X} (hxy : x = y)
    (r : X.presheaf.stalk x) :
    (X.presheaf.stalkCongr (.of_eq hxy)).hom r ∈ Ideal.map (baseGerm f y).hom (maximalIdeal A) ↔
      r ∈ Ideal.map (baseGerm f x).hom (maximalIdeal A) := by
  subst y
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.id_apply]

private theorem specMap_closedPoint_of_isLocalHom {A B : Type u}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (i : A →+* B) [IsLocalHom i] :
    Spec.map (CommRingCat.ofHom i) (closedPoint B) = closedPoint A :=
  PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap i)

private theorem isIso_residueFieldMap_specMap_closedPoint {A B : Type u}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (i : A →+* B) [IsLocalHom i] (hi : Function.Surjective ((residue B).comp i)) :
    IsIso ((Spec.map (CommRingCat.ofHom i)).residueFieldMap (closedPoint B)) := by
  let b := CommRingCat.ofHom i
  let g := Spec.map b
  let y : Spec (CommRingCat.of B) := closedPoint B
  let e := closedPointStalkComparison (CommRingCat.of A) (g y) (specMap_closedPoint_of_isLocalHom i)
  let t : CommRingCat.of B ⟶ (Spec (CommRingCat.of B)).presheaf.stalk y :=
    (stalkClosedPointIso (CommRingCat.of B)).inv
  have hg : e.hom ≫ g.stalkMap y = b ≫ t := by
    apply (cancel_mono (stalkClosedPointIso (CommRingCat.of B)).hom).mp
    simp only [Category.assoc]
    rw [show e.hom = _ from closedPointStalkComparison_hom _ _ _,
      Category.assoc, ← Scheme.stalkClosedPointTo, Scheme.germ_stalkClosedPointTo_Spec,
      Iso.inv_hom_id_assoc]
    simp only [t, Iso.inv_hom_id, Category.comp_id]
  have hcomp : e.hom ≫ (Spec (CommRingCat.of A)).residue (g y) ≫ g.residueFieldMap y =
      b ≫ t ≫ (Spec (CommRingCat.of B)).residue y := by
    rw [Scheme.residue_residueFieldMap g, ← Category.assoc, hg, Category.assoc]
  have hsurj : Function.Surjective (g.residueFieldMap y) := by
    intro k
    have ht : Function.Surjective t :=
      (stalkClosedPointIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv.surjective
    obtain ⟨v, hv⟩ := ((Spec (CommRingCat.of B)).residue_surjective y).comp ht k
    obtain ⟨u, hu⟩ := hi (residue B v)
    refine ⟨(Spec (CommRingCat.of A)).residue (g y) (e.hom u), ?_⟩
    have h := congrArg (fun k : CommRingCat.of A ⟶ (Spec (CommRingCat.of B)).residueField y ↦ k u)
      hcomp
    refine h.trans (Eq.trans ?_ hv)
    change residue ((Spec (CommRingCat.of B)).presheaf.stalk y) (t (i u)) =
      residue ((Spec (CommRingCat.of B)).presheaf.stalk y) (t v)
    have : IsLocalHom t.hom := IsLocalHom.of_surjective t.hom ht
    exact ((ResidueField.map_residue t.hom (i u)).symm.trans
      (congrArg (ResidueField.map t.hom) hu)).trans (ResidueField.map_residue t.hom v)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(g.residueFieldMap y).hom.injective, hsurj⟩

/-- Membership in the closed-fibre ideal descends along a local base change that induces an
isomorphism on residue fields. -/
theorem mem_map_maximalIdeal_of_stalkMap_mem_map_maximalIdeal_of_iso_pullback
    {A A₁ : Type u} [CommRing A] [IsLocalRing A] [CommRing A₁] [IsLocalRing A₁]
    (ι₁ : A₁ →+* A) [IsLocalHom ι₁] (hres₁ : Function.Surjective ((IsLocalRing.residue A).comp ι₁))
    {X X₁ : Scheme.{u}} (toBase : X ⟶ Spec (CommRingCat.of A)) (f₁ : X₁ ⟶ Spec (CommRingCat.of A₁))
    (e₁ : X ≅ pullback f₁ (Spec.map (CommRingCat.ofHom ι₁)))
    (he₁ : e₁.hom ≫ pullback.snd f₁ (Spec.map (CommRingCat.ofHom ι₁)) = toBase)
    (x : X) (hx : toBase.base x = IsLocalRing.closedPoint A)
    (r : X₁.presheaf.stalk ((e₁.hom ≫ pullback.fst f₁ (Spec.map (CommRingCat.ofHom ι₁))).base x))
    (hr : ((e₁.hom ≫ pullback.fst f₁ (Spec.map (CommRingCat.ofHom ι₁))).stalkMap x).hom r ∈
      Ideal.map ((X.presheaf.germ ⊤ x trivial).hom.comp
        (toBase.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom))
        (IsLocalRing.maximalIdeal A)) :
    r ∈ Ideal.map ((X₁.presheaf.germ ⊤ ((e₁.hom ≫ pullback.fst f₁ (Spec.map (CommRingCat.ofHom
      ι₁))).base x)
        trivial).hom.comp (f₁.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A₁)).inv.hom))
      (IsLocalRing.maximalIdeal A₁) := by
  let g := Spec.map (CommRingCat.ofHom ι₁)
  let π := e₁.hom ≫ pullback.fst f₁ g
  have hP : IsPullback π toBase f₁ g :=
    IsPullback.of_iso_pullback
      ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he₁]⟩ e₁ rfl he₁
  let y : Spec (CommRingCat.of A) := closedPoint A
  obtain ⟨z, hz⟩ : ∃ z : toBase.fiber y, toBase.fiberι y z = x := by
    have hxrange : x ∈ Set.range (toBase.fiberι y) := by
      erw [toBase.range_fiberι]
      exact hx
    exact hxrange
  subst x
  let ρ := toBase.fiberι y
  let ρ₁ := f₁.fiberι (g y)
  let m : toBase.fiber y ⟶ f₁.fiber (g y) :=
    pullback.map _ _ _ _ π (Spec.map (g.residueFieldMap y)) g hP.w.symm
      (by erw [g.SpecMap_residueFieldMap_fromSpecResidueField])
  have : IsIso (g.residueFieldMap y) := isIso_residueFieldMap_specMap_closedPoint ι₁ hres₁
  have : IsIso m := (isPullback_fiberToSpecResidueField_of_isPullback hP y).isIso_fst_of_isIso
  have hm : m ≫ ρ₁ = ρ ≫ π := by
    simp only [m, ρ, ρ₁, Scheme.Hom.fiberι, pullback.map]
    erw [pullback.lift_fst]
    rfl
  have hpoint : π (ρ z) = ρ₁ (m z) :=
    congrArg (fun f : toBase.fiber y ⟶ X₁ ↦ f z) hm.symm
  let e := X₁.presheaf.stalkCongr (.of_eq hpoint)
  have hmap : π.stalkMap (ρ z) ≫ ρ.stalkMap z =
      e.hom ≫ ρ₁.stalkMap (m z) ≫ m.stalkMap z := by
    have h := Scheme.Hom.stalkMap_congr_hom (ρ ≫ π) (m ≫ ρ₁) hm.symm z
    simp only [Scheme.Hom.stalkMap_comp] at h
    exact h
  have hvanish : ρ.stalkMap z (π.stalkMap (ρ z) r) = 0 := by
    change (ρ.stalkMap z).hom ((π.stalkMap (ρ z)).hom r) = 0
    erw [← RingHom.mem_ker, toBase.ker_stalkMap_fiberι,
      ← map_maximalIdeal_baseGerm toBase (ρ z) hx]
    exact hr
  have hvanish₁ : ρ₁.stalkMap (m z) (e.hom r) = 0 := by
    have : IsIso (m.stalkMap z) := ((isIso_iff_isIso_stalkMap m).mp inferInstance).2 z
    apply (asIso (m.stalkMap z)).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    exact (congrArg (fun f : X₁.presheaf.stalk (π (ρ z)) ⟶ (toBase.fiber y).presheaf.stalk z ↦
      f r) hmap).symm.trans hvanish
  have hclose₁ : f₁ (ρ₁ (m z)) = closedPoint A₁ := by
    rw [← hpoint]
    exact (congrArg (fun f : X ⟶ Spec (CommRingCat.of A₁) ↦ f (ρ z)) hP.w).trans
      ((congrArg g hx).trans (specMap_closedPoint_of_isLocalHom ι₁))
  have hr₁ : e.hom r ∈ Ideal.map (baseGerm f₁ (ρ₁ (m z))).hom (maximalIdeal A₁) := by
    rw [map_maximalIdeal_baseGerm f₁ _ hclose₁, ← f₁.ker_stalkMap_fiberι]
    exact RingHom.mem_ker.mpr hvanish₁
  exact (stalkCongr_mem_closedFibreIdeal_iff f₁ hpoint r).mp hr₁

end AlgebraicGeometry
