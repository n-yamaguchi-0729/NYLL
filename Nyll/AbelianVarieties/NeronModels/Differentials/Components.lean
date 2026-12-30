/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AbelianVarieties.NeronModels.Differentials.ComponentData
public import Nyll.AbelianVarieties.NeronModels.Differentials.Order
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.Affine.OpenNeighborhoods
public import Nyll.SchemeTheory.Affine.StalkLocalization
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.Differentials.Bases
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.Modules.Differentials.TopFormMaps
public import Nyll.SchemeTheory.Modules.Differentials.Pullback
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.Morphisms.OpenImmersionCriteria
public import Nyll.SchemeTheory.Morphisms.SmoothnessCriteria
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
public import Nyll.SchemeTheory.Affine.SectionsBaseChange
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Component valuations and comparison of top differential forms -/

@[expose] public section

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

section

namespace NeronModelInfra.ComponentReading

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian

universe u

theorem isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)}
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).val ≫ T'.e.val =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).val ≫ T.e.val) :
    let : Algebra R (T.Y.presheaf.stalk T.y) := T.algebra
    let φ : T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩) ⟶ T.Y.presheaf.stalk T.y :=
      u.val.stalkMap ⟨T.y, hyW⟩ ≫ (W.stalkIso ⟨T.y, hyW⟩).hom
    let : Algebra (T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) :=
      φ.hom.toAlgebra
    let : Algebra (T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk
      T.y)) :=
      ((algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y))).comp
        φ.hom).toAlgebra
    let : Algebra R (T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩)) := stalkAlgebra T'.f (u.val.base
      ⟨T.y, hyW⟩)
    IsDomain (T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩)) ∧
      Function.Injective φ.hom ∧
      IsScalarTower R (T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) ∧
      IsFractionRing (T'.Y.presheaf.stalk (u.val.base ⟨T.y, hyW⟩)) (FractionRing
        (T.Y.presheaf.stalk T.y)) := by
  intro source φ via frac base
  let a : (W : Scheme.{u}) := ⟨T.y, hyW⟩
  let A := T'.Y.presheaf.stalk (u.val a)
  let B := T.Y.presheaf.stalk T.y
  let C := (W : Scheme.{u}).presheaf.stalk a
  let e : C ≃+* B := (W.stalkIso a).commRingCatIsoToRingEquiv
  have : Smooth T.f := T.smooth
  have : Smooth T'.f := T'.smooth
  have : IsDomain A :=
    (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R T'.f (u.val a)).1
  have : IsDomain B := T.isDomain
  have : IsDomain C := MulEquiv.isDomain B e.toMulEquiv
  let j := pullback.fst (W.ι ≫ T.f) (specGenericFibreInclusion R K)
  have : IsOpenImmersion (j.opensRange.ι ≫ u.val) := by
    have : IsOpenImmersion T.e.val := T.isOpenImmersion
    have : IsOpenImmersion T'.e.val := T'.isOpenImmersion
    let v := genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩
    let w := genericFibreRestrict R K T'.f (W.ι ≫ T.f) u
    have : IsOpenImmersion (v.val ≫ pullback.fst T.f (specGenericFibreInclusion R K)) := by
      unfold v
      rw [genericFibreRestrict_coe_comp_fst]
      exact inferInstanceAs (IsOpenImmersion (j ≫ W.ι))
    have : IsOpenImmersion v.val :=
      IsOpenImmersion.of_comp _ (pullback.fst T.f (specGenericFibreInclusion R K))
    have : IsOpenImmersion (w.val ≫ T'.e.val) := by
      rw [show w.val ≫ T'.e.val = v.val ≫ T.e.val from hu]
      infer_instance
    have : IsOpenImmersion w.val := IsOpenImmersion.of_comp _ T'.e.val
    rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc j,
      ← show w.val ≫ pullback.fst T'.f (specGenericFibreInclusion R K) = j ≫ u.val from
        genericFibreRestrict_coe_comp_fst _ _ _ _ _]
    infer_instance
  let : Algebra A (FractionRing C) :=
    ((algebraMap C (FractionRing C)).comp (u.val.stalkMap a).hom).toAlgebra
  have : IsFractionRing A (FractionRing C) := fractionAtFlatChart K (W.ι ≫ T.f) u.val a
  have fraction : IsFractionRing A (FractionRing B) := by
    refine IsFractionRing.of_algEquiv (K := FractionRing C) (L := FractionRing B)
      (AlgEquiv.ofCommutes
      (e := IsFractionRing.ringEquivOfRingEquiv e) ?_)
    intro r
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e ((u.val.stalkMap a).hom r)
  refine ⟨inferInstance, fun r t h => IsFractionRing.injective A (FractionRing B)
    (congrArg (algebraMap B (FractionRing B)) h), ?_, fraction⟩
  have triangle : CommRingCat.ofHom (algebraMap R B) = CommRingCat.ofHom (algebraMap R A) ≫ φ := by
    apply Spec.map_injective
    rw [← T.halg, Spec.map_comp,
      ← fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra T'.f (u.val a)]
    change _ = Spec.map (u.val.stalkMap a ≫ (W.stalkIso a).hom) ≫
      T'.Y.fromSpecStalk (u.val a) ≫ T'.f
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc,
      u.property, ← Scheme.SpecMap_stalkMap_fromSpecStalk_assoc W.ι (x := a),
      ← W.stalkIso_inv a, ← Category.assoc]
    erw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    rfl
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom triangle)

end NeronModelInfra.ComponentReading

end

section

namespace NeronModelInfra.MinimalComponentData

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian

universe u

/-- Two generically compatible charts give the same point as soon as
their projections to the models come from one point of their common domain. -/
private theorem sharedChart {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y W G S : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {s : W ⟶ Spec (.of R)} (u : SchemeHomOver s f) (v : SchemeHomOver s g)
    {a : pullback f (specGenericFibreInclusion R K) ⟶ G}
    {b : pullback g (specGenericFibreInclusion R K) ⟶ G}
    (eq : (genericFibreRestrict R K f s u).val ≫ a =
      (genericFibreRestrict R K g s v).val ≫ b)
    (q : S ⟶ W) (x : S ⟶ pullback f (specGenericFibreInclusion R K))
    (y : S ⟶ pullback g (specGenericFibreInclusion R K))
    (hx : x ≫ pullback.fst f (specGenericFibreInclusion R K) = q ≫ u.val)
    (hy : y ≫ pullback.fst g (specGenericFibreInclusion R K) = q ≫ v.val) :
    x ≫ a = y ≫ b := by
  let δ := specGenericFibreInclusion R K
  have sq : IsPullback (genericFibreRestrict R K f s u).val
      (pullback.fst s δ) (pullback.fst f δ) u.val := fibreRestrictAlong_cartesian δ f s u
  let z := sq.lift x q hx
  have first : z ≫ (genericFibreRestrict R K f s u).val = x := sq.lift_fst _ _ _
  have second : z ≫ (genericFibreRestrict R K g s v).val = y := by
    rw [← cancel_mono (pullback.fst g (specGenericFibreInclusion R K)), Category.assoc,
      genericFibreRestrict_coe_comp_fst, ← Category.assoc, hy]
    exact congrArg (· ≫ v.val) (sq.lift_snd x q hx)
  rw [← first, Category.assoc, eq, ← Category.assoc, second]

private theorem stalk_chart_maps {R : Type u} [CommRing R]
    {X Y W : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    (b : W ⟶ X) (i : W ⟶ Y) [IsOpenImmersion b] [IsOpenImmersion i]
    (a : W) (overBase : b ≫ f = i ≫ g)
    [Algebra R (X.presheaf.stalk (b a))] [Algebra R (Y.presheaf.stalk (i a))]
    (hx : X.fromSpecStalk (b a) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk (b a)))))
    (hy : Y.fromSpecStalk (i a) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk (i a))))) :
    ∃ φ : Y.presheaf.stalk (i a) →+* X.presheaf.stalk (b a),
      Function.Bijective φ ∧
      φ.comp (algebraMap R (Y.presheaf.stalk (i a))) = algebraMap R (X.presheaf.stalk (b a)) ∧
      ∃ p : Spec (X.presheaf.stalk (b a)) ⟶ W,
        p ≫ b = X.fromSpecStalk (b a) ∧
        Spec.map (CommRingCat.ofHom φ) ≫ Y.fromSpecStalk (i a) = p ≫ i := by
  let A := Y.presheaf.stalk (i a)
  let B := X.presheaf.stalk (b a)
  let k := inv (b.stalkMap a)
  let φ : A →+* B := (i.stalkMap a ≫ k).hom
  have bij : Function.Bijective φ := ConcreteCategory.bijective_of_isIso (i.stalkMap a ≫ k)
  let p := Spec.map k ≫ W.fromSpecStalk a
  have pb : p ≫ b = X.fromSpecStalk (b a) := by
    unfold p k
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc,
      ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have pi : Spec.map (CommRingCat.ofHom φ) ≫ Y.fromSpecStalk (i a) = p ≫ i := by
    change Spec.map (i.stalkMap a ≫ k) ≫ Y.fromSpecStalk (i a) = _
    unfold p
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]
  have linear : φ.comp (algebraMap R A) = algebraMap R B := by
    have triangle : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap R A))) =
        Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hy, ← hx,
        ← Category.assoc, pi, Category.assoc, ← overBase, ← Category.assoc, pb]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective triangle)
  exact ⟨φ, bij, linear, p, pb, pi⟩

private theorem fraction_chart_tower {R K A B F : Type u}
    [CommRing R] [IsDomain R] [Field K] [CommRing A] [IsDomain A] [CommRing B] [Field F]
    [Algebra R K] [IsFractionRing R K] [Algebra R A] [Algebra R B]
    [Algebra K (FractionRing A)] [IsScalarTower R K (FractionRing A)]
    [Algebra R F] [Algebra K F] [Algebra B F] [IsScalarTower R B F] [IsScalarTower R K F]
    (φ : A →+* B) (linear : φ.comp (algebraMap R A) = algebraMap R B)
    (ψ : FractionRing A →+* F)
    (lift : ψ.comp (algebraMap A (FractionRing A)) = (algebraMap B F).comp φ) :
    let _ := ψ.toAlgebra
    IsScalarTower K (FractionRing A) F := by
  intro
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext (nonZeroDivisors R)
  change (algebraMap K F).comp (algebraMap R K) =
    (ψ.comp (algebraMap K (FractionRing A))).comp (algebraMap R K)
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R K (FractionRing A),
    IsScalarTower.algebraMap_eq R A (FractionRing A), ← RingHom.comp_assoc, lift,
    RingHom.comp_assoc, linear, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

theorem exists_ringHom_stalk_chart_comp_eq_pointGenericFibre_of_forall_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.val]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (_ : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).val)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).val ≫ e.val =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).val ≫ (D.C c).e.val)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).val.base)
    (ξ : ↥X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : ↥X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ)
    [Algebra R (X.presheaf.stalk ξ)]
    (halgX : X.fromSpecStalk ξ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk
      ξ))))
    (F : Type u) [Field F] [Algebra (X.presheaf.stalk ξ) F] [Algebra R F] [Algebra K F]
    [IsScalarTower R (X.presheaf.stalk ξ) F] [IsScalarTower R K F]
    (hinj : Function.Injective (algebraMap (X.presheaf.stalk ξ) F)) :
    ∃ (c : D.ι) (φ : ((D.C c).Y.presheaf.stalk (D.C c).y) →+* (X.presheaf.stalk ξ))
      (_ : (j c).val.base ⟨(D.C c).y, hyV c⟩ = ξ)
      (_ : Function.Bijective φ) (_ : IsLocalHom φ)
      (_ : let : Algebra R ((D.C c).Y.presheaf.stalk (D.C c).y) := (D.C c).algebra;
        φ.comp (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y)) =
          algebraMap R (X.presheaf.stalk ξ))
      (_ : Algebra (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F)
      (_ : let : Algebra ((D.C c).Y.presheaf.stalk (D.C c).y) F := ((algebraMap
        (X.presheaf.stalk ξ) F).comp φ).toAlgebra
           IsScalarTower ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C
             c).Y.presheaf.stalk (D.C c).y)) F)
      (_ : let : Algebra K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) := (D.C c).algebraK;
        IsScalarTower K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F),
      let : Algebra K Γ(XK, (D.C c).U) := gK.sectionsAlgebra (D.C c).U
      let : Algebra Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) := (D.C
        c).algebraU
      let : Algebra Γ(XK, (D.C c).U) F :=
        ((algebraMap (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F).comp (algebraMap
          Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)))).toAlgebra
      Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, (D.C c).U) F)) ≫ (D.C c).hU.fromSpec =
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨X.fromSpecStalk ξ, halgX⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap
              R (X.presheaf.stalk ξ)))) f))
          e).val := by
  obtain ⟨c, t, ht⟩ := hcover ξ
  let T := D.C c
  let a : (V c : Scheme.{u}) := ⟨T.y, hyV c⟩
  let i := (V c).ι
  let b := (j c).val
  have : IsOpenImmersion b := hjopen c
  have overBase : b ≫ f = i ≫ T.f := (j c).property
  have atPoint (z : (V c : Scheme.{u})) : f (b z) = T.f (i z) :=
    congrArg (fun q : (V c : Scheme.{u}) ⟶ Spec (.of R) => q z) overBase
  have gen : a ⤳ t := (subtype_specializes_iff _ _).mpr
    (D.hgen c (i t) ((atPoint t).symm.trans ((congrArg f ht).trans hξ)))
  have eq : b a = ξ := hξmax _ (by rw [← ht]; exact gen.map b.continuous)
    ((atPoint a).trans T.hy)
  subst eq
  let A := T.Y.presheaf.stalk T.y
  let B := X.presheaf.stalk (b a)
  let : Algebra R A := T.algebra
  have : IsDomain A := T.isDomain
  let : Algebra K (FractionRing A) := T.algebraK
  have : IsScalarTower R K (FractionRing A) := T.isScalarTower
  obtain ⟨φ, bij, linear, p, pb, pi⟩ :=
    @stalk_chart_maps R _ X T.Y _ f T.f b i _ _ a overBase _ T.algebra halgX T.halg
  let : Algebra A F := ((algebraMap B F).comp φ).toAlgebra
  let ψ : FractionRing A →+* F := IsFractionRing.lift
    (show Function.Injective (algebraMap A F) from hinj.comp bij.injective)
  let extension : Algebra (FractionRing A) F := ψ.toAlgebra
  have lift : ψ.comp (algebraMap A (FractionRing A)) = (algebraMap B F).comp φ :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap
      (show Function.Injective (algebraMap A F) from
      hinj.comp bij.injective) r
  have tower : IsScalarTower A (FractionRing A) F := IsScalarTower.of_algebraMap_eq' lift.symm
  have compat : IsScalarTower K (FractionRing A) F :=
    fraction_chart_tower (K := K) (R := R) (A := A) (B := B) φ linear ψ lift
  refine ⟨c, φ, rfl, bij, IsLocalHom.of_surjective _ bij.surjective, linear,
    extension, tower, compat, ?_⟩
  let : Algebra K Γ(XK, T.U) := gK.sectionsAlgebra T.U
  let : Algebra Γ(XK, T.U) (FractionRing A) := T.algebraU
  let x := pointGenericFibre (K := K) (K' := F)
    (⟨X.fromSpecStalk (b a), halgX⟩ :
      SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) f)
  let y := pointGenericFibre (K := K) (K' := FractionRing A)
    (⟨T.Y.fromSpecStalk T.y, T.halg⟩ :
      SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) T.f)
  let q := Spec.map (CommRingCat.ofHom (algebraMap B F)) ≫ p
  let r := Spec.map (CommRingCat.ofHom ψ)
  let s := i ≫ T.f
  change Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap Γ(XK, T.U) (FractionRing A)))) ≫
    T.hU.fromSpec = x.val ≫ e.val
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, T.hx, schemeHomOverComp_coe]
  change r ≫ y.val ≫ T.e.val = _
  rw [← Category.assoc]
  symm
  refine sharedChart (j c) (⟨i, rfl⟩ : SchemeHomOver s T.f) (hjchart c) q x.val (r ≫ y.val) ?_ ?_
  · unfold x q
    rw [pointGenericFibre_coe_comp_fst, Category.assoc, pb]
  · unfold y r q
    rw [Category.assoc, pointGenericFibre_coe_comp_fst]
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap A (FractionRing A))) ≫ T.Y.fromSpecStalk T.y = _
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, lift]
    change Spec.map (CommRingCat.ofHom ((algebraMap B F).comp (φ : A →+* B))) ≫
      T.Y.fromSpecStalk T.y = (Spec.map (CommRingCat.ofHom (algebraMap B F)) ≫ p) ≫ i
    erw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, pi, Category.assoc]

end NeronModelInfra.MinimalComponentData

end

section

namespace NeronModelInfra.ComponentReading

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopFormOrder

universe u

private theorem specializationExponent
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)}
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R
      (T.Y.presheaf.stalk y₁))))
    (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
    (w : (T.Y.presheaf.stalk y₁)ˣ) (m : ℤ)
    (h : ∀ (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
        [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
        (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
        (_hKU : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
        (_hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
          (schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
                SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk
                  y₁)))) T.f))
            T.e).val)
        (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
        (_hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE
          le_top).op ω),
        let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
        TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
          (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
              algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ m) •
            TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
              (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b')) :
    m = T.n := by
  let A := T.Y.presheaf.stalk y₁
  let B := T.Y.presheaf.stalk T.y
  let L := FractionRing B
  let : Algebra R B := T.algebra
  let : Algebra K L := T.algebraK
  let : Algebra A B := (T.Y.presheaf.stalkSpecializes hgen).hom.toAlgebra
  let : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  let : SMul B L := (inferInstance : Algebra B L).toSMul
  let : SMul A L := (inferInstance : Algebra A L).toSMul
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' (R := A) (S := B) (A := L) rfl
  have : Smooth T.f := T.smooth
  have : IsDomain A :=
    (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R T.f y₁).1
  have : IsScalarTower R K L := T.isScalarTower
  have : IsScalarTower R A B := by
    have eq : CommRingCat.ofHom (algebraMap R B) =
        CommRingCat.ofHom (algebraMap R A) ≫ T.Y.presheaf.stalkSpecializes hgen := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← T.halg, ← halg₁, ← Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom eq)
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq A B L, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R A B, ← IsScalarTower.algebraMap_eq R B L])
  let S := ((IsLocalRing.maximalIdeal B).under A).primeCompl
  have : IsLocalization S B :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes (X := T.Y) hgen
  have : IsFractionRing A L :=
    SchemeTheory.DVRStalks.BirationalFractionFields.Localizations.isFractionRing_of_localization_iso
      S (algebraMap A B) (RingHom.id B) Function.injective_id (RingEquiv.refl B) (fun _ => rfl)
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization S
  have bij : Function.Bijective (KaehlerDifferential.mapBaseChange R A B) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).bijective
  let : Algebra Γ(XK, T.U) L := T.algebraU
  let : Algebra K Γ(XK, T.U) := gK.sectionsAlgebra T.U
  have : IsScalarTower K Γ(XK, T.U) L := T.isScalarTowerU
  have form := h L T.U T.hU T.isScalarTowerU (by
    rw [T.hx, schemeHomOverComp_coe, schemeHomOverComp_coe]
    apply congrArg (· ≫ T.e.val)
    rw [← cancel_mono (pullback.fst T.f (specGenericFibreInclusion R K)),
      pointGenericFibre_coe_comp_fst, pointGenericFibre_coe_comp_fst]
    change Spec.map (CommRingCat.ofHom (algebraMap B L)) ≫ T.Y.fromSpecStalk T.y =
      Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ T.Y.fromSpecStalk y₁
    conv_rhs => rw [IsScalarTower.algebraMap_eq A B L, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom (algebraMap B L)) ≫ ·)
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hgen).symm) T.ωU T.hωU
  obtain ⟨_, _, localMap, index⟩ :=
    isIndexOneExtension_stalk_of_smooth_of_forall_specializes T.f T.y T.hy T.hmax T.halg
  have val := (le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
    R K A B L ϖ hϖ index.map_maximalIdeal d b' T.b m w _ form).2.mpr bij
  rw [T.ha] at val
  exact val.symm.trans ((integralTopForms_eq_span_and_ord_smul_of_basis R K B L d T.b).2
    T.a T.ha0 (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K B L d T.b).1)

end NeronModelInfra.ComponentReading
end

section

namespace AbelianVarieties.NOSProofs.ComponentConstruction

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian

universe u

noncomputable section

open SchemeTheory.NOSProofs.DifferentialBases
open SchemeTheory.TopFormMaps.AffineCharts
open AbelianVarieties.NOSProofs.AffineExteriorSections

private theorem modelDimension {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Scheme.{u}} {f : Y ⟶ Spec (.of R)} [Smooth f] {g : X ⟶ Spec (.of K)}
    (n : ℕ) [SmoothOfRelativeDimension n g]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) g)
    [IsOpenImmersion e.val] : SmoothOfRelativeDimension n f := by
  have : SmoothOfRelativeDimension n (pullback.snd f (specGenericFibreInclusion R K)) := by
    have comp : SmoothOfRelativeDimension (0 + n) (e.val ≫ g) := inferInstance
    rwa [zero_add, e.property] at comp
  exact smoothOfRelativeDimension_of_smooth_of_genericFibre K f n

/-- Write a frame in affine exterior coordinates, retaining the generator property. -/
private theorem frameCoordinates {K : Type u} [Field K] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of K)) {d : ℕ} {ω : Γ(g.topDifferentials d, ⊤)}
    (frame : Scheme.Modules.IsFrameOn ω ⊤) {U : X.Opens} (aff : IsAffineOpen U) :
    ∃ v : ⋀[Γ(X, U)]^d (g.kaehlerPresheaf.obj (op U)),
      g.topToSections d U v = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω ∧
      Function.Bijective fun c : Γ(X, U) => c • v := by
  have bij := g.topToSections_bijective_of_isAffineOpen d aff
  obtain ⟨v, hv⟩ := bij.surjective ((g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  refine ⟨v, hv, (Function.Bijective.of_comp_iff' bij _).mp ?_⟩
  have h := frame.bijective (W := U) le_top le_top
  rw [← hv] at h
  refine Eq.mpr (congrArg Function.Bijective ?_) h
  funext c
  simp only [Function.comp_apply, ExteriorSections.topToSections_eq, map_smul,
    ExteriorSections.unitD_smul]

/-- A field point of an affine neighbourhood evaluates sections compatibly
with the base field. -/
theorem evaluateSections {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of K)) (p : Spec (.of L) ⟶ X)
    (hp : p ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    {U : X.Opens} (aff : IsAffineOpen U) (mem : p (IsLocalRing.closedPoint L) ∈ U) :
    let : Algebra K Γ(X, U) := g.sectionsAlgebra U
    ∃ (_ : Algebra Γ(X, U) L), IsScalarTower K Γ(X, U) L ∧
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) L)) ≫ aff.fromSpec = p := by
  intro base
  obtain ⟨r, hr⟩ := exists_ringHom_of_mem aff p mem
  let : Algebra Γ(X, U) L := r.toAlgebra
  refine ⟨r.toAlgebra, IsScalarTower.of_algebraMap_eq' ?_, hr⟩
  have triangle : CommRingCat.ofHom (algebraMap K L) =
      CommRingCat.ofHom (algebraMap K Γ(X, U)) ≫ CommRingCat.ofHom r := by
    apply Spec.map_injective
    have fac : Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) = aff.fromSpec ≫ g :=
      Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp g aff
    rw [Spec.map_comp, fac, ← Category.assoc, hr, hp]
  exact congrArg CommRingCat.Hom.hom triangle

private theorem nonzero_generic_frame
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (.of K)) {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) gK)
    [IsPreimmersion x.val]
    (maximal : ∀ z : XK, z ⤳ x.val (IsLocalRing.closedPoint L) →
      z = x.val (IsLocalRing.closedPoint L)) :
    ∃ (U : XK.Opens) (aff : IsAffineOpen U) (_ : Algebra Γ(XK, U) L)
      (_ : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
           IsScalarTower K Γ(XK, U) L)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) L)) ≫ aff.fromSpec = x.val)
      (v : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U))),
      gK.topToSections d U v = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω ∧
      (let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
       TopFormOrder.topFormMap K K Γ(XK, U) L d v ≠ 0) := by
  let t := IsLocalRing.closedPoint L
  obtain ⟨U, mem, aff, ⟨b⟩⟩ := smoothFormChart gK d (x.val t)
  let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
  obtain ⟨eval, compat, triangle⟩ := evaluateSections gK x.val x.property aff mem
  obtain ⟨v, hv, frame⟩ := frameCoordinates gK hω aff
  have : Smooth gK := SmoothOfRelativeDimension.smooth (n := d) (f := gK)
  have : IsReduced XK := isReduced_of_smooth_of_isReduced gK
  let M := (aff.primeIdealOf ⟨x.val t, mem⟩).asIdeal.primeCompl
  have : IsLocalization M L := aff.isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes
    (x.val t) mem maximal L x.val rfl triangle
  have nonzero := TopFormOrder.topFormMap_ne_zero_of_bijective_smul_of_isLocalization
    K Γ(XK, U) L M d b v frame
  exact ⟨U, aff, eval, compat, triangle, v, hv, nonzero⟩

theorem _root_.NeronModelInfra.exists_componentReading_data_of_smooth_of_forall_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.val]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    ∃ (_ : IsDomain (Y.presheaf.stalk y)) (_ : IsDiscreteValuationRing (Y.presheaf.stalk y))
      (_algebra : Algebra R (Y.presheaf.stalk y))
      (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R
        (Y.presheaf.stalk y))))
      (_algebraK : Algebra K (FractionRing (Y.presheaf.stalk y)))
      (_ : IsScalarTower R K (FractionRing (Y.presheaf.stalk y)))
      (b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R]))
      (U : XK.Opens) (hU : IsAffineOpen U)
      (_algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U;
        IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))
      (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk
        y)))) ≫ hU.fromSpec =
        (schemeHomOverComp
          (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
            (⟨Y.fromSpecStalk y, halg⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
          e).val)
      (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
      (_ : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
      (a : FractionRing (Y.presheaf.stalk y)),
      (let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U;
        TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
          a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk
            y)) d
            (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)) ∧
      a ≠ 0 := by
  let A := Y.presheaf.stalk y
  let base : Algebra R A := stalkAlgebra f y
  have fac : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f y
  obtain ⟨dom, dvr, _, _⟩ := isIndexOneExtension_stalk_of_smooth_of_forall_specializes
    f y hy hmax fac
  have : SmoothOfRelativeDimension d f := modelDimension d e
  obtain ⟨basis⟩ :=
    SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
      f d y fac
  have := flat_fromSpecStalk Y y
  have : Module.Flat R A := by
    rw [← RingHom.flat_algebraMap_iff]
    apply Flat.SpecMap_iff.mp
    erw [← fac]
    infer_instance
  let L := FractionRing A
  have inj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp
      (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)
  let field : Algebra K L := (IsFractionRing.lift (K := K) inj).toAlgebra
  have tower : IsScalarTower R K L :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap (K := K) inj r).symm
  let p := pointGenericFibre (K := K) (K' := L)
    (⟨Y.fromSpecStalk y, fac⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) f)
  let x := schemeHomOverComp p e
  let t := IsLocalRing.closedPoint L
  let j := pullback.fst f (specGenericFibreInclusion R K)
  let q := Spec.map (CommRingCat.ofHom (algebraMap A L))
  have : Flat q := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat L (nonZeroDivisors A)))
  have : IsPreimmersion q := IsPreimmersion.of_isLocalization (nonZeroDivisors A)
  have first : p.val ≫ j = q ≫ Y.fromSpecStalk y := pointGenericFibre_coe_comp_fst _
  have : Flat (p.val ≫ j) := by rw [first]; infer_instance
  have : IsPreimmersion (p.val ≫ j) := by rw [first]; infer_instance
  have : IsPreimmersion p.val := IsPreimmersion.of_comp _ j
  have : IsPreimmersion x.val := inferInstanceAs (IsPreimmersion (p.val ≫ e.val))
  have maximal : ∀ z : XK, z ⤳ x.val t → z = x.val t := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Flat.generalizingMap e.val (show z ⤳ e.val (p.val t) from hz)
    obtain ⟨s, _, hs⟩ := Flat.generalizingMap (p.val ≫ j)
      (show j v ⤳ (p.val ≫ j) t from hv.map j.continuous)
    rw [Subsingleton.elim s t] at hs
    exact congrArg e.val (j.isOpenEmbedding.injective hs.symm)
  obtain ⟨U, aff, eval, compat, triangle, v, hv, nonzero⟩ :=
    nonzero_generic_frame gK hω x maximal
  let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
  obtain ⟨a, ha⟩ := (TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq
    R K A L d basis).2 (TopFormOrder.topFormMap K K Γ(XK, U) L d v)
  refine ⟨dom, dvr, base, fac, field, tower, basis, U, aff, eval, compat, triangle, v, hv,
    a, ha, fun zero => nonzero ?_⟩
  rw [ha, zero, zero_smul]

end
end AbelianVarieties.NOSProofs.ComponentConstruction
end

section

namespace NeronModelInfra.ComponentReading

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AbelianVarieties.NOSProofs.ComponentConstruction
open SchemeTheory.TopFormMaps.AffineCharts

universe u

theorem exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R
      (T.Y.presheaf.stalk y₁))))
    (L : Type u) [Field L] [Algebra (T.Y.presheaf.stalk y₁) L] [Algebra R L] [Algebra K L]
    [IsScalarTower R (T.Y.presheaf.stalk y₁) L] [IsScalarTower R K L]
    (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) L]
    (hKU : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) L)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) L)) ≫ hU.fromSpec =
      (schemeHomOverComp
        (pointGenericFibre (K := K) (K' := L)
          (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))))
              T.f))
        T.e).val)
    (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
    (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    ∃ (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
      (w : (T.Y.presheaf.stalk y₁)ˣ),
      let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
      TopFormOrder.topFormMap K K Γ(XK, U) L d ωU =
        (algebraMap (T.Y.presheaf.stalk y₁) L (w : (T.Y.presheaf.stalk y₁)) *
            algebraMap (T.Y.presheaf.stalk y₁) L (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ T.n) •
          TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) L d
            (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b') := by
  have : Smooth T.f := T.smooth
  have : SmoothOfRelativeDimension d T.f := modelDimension d T.e
  let O := T.Y.presheaf.stalk y₁
  have : IsDomain O :=
    (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R T.f y₁).1
  obtain ⟨ne, prime⟩ := Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint
    ϖ hϖ T.f y₁ hy₁ halg₁
  obtain ⟨W, mem, aff, ⟨basis⟩⟩ :=
    SchemeTheory.NOSProofs.DifferentialBases.smoothFormChart T.f d y₁
  let A := Γ(T.Y, W)
  let : Algebra R A := T.f.sectionsAlgebra W
  let : Algebra A O := (T.Y.presheaf.germ W y₁ mem).hom.toAlgebra
  let P := (aff.primeIdealOf ⟨y₁, mem⟩).asIdeal
  have : IsLocalization.AtPrime O P := aff.isLocalization_stalk ⟨y₁, mem⟩
  have base : Spec.map (CommRingCat.ofHom (algebraMap R A)) = aff.fromSpec ≫ T.f :=
    Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp T.f aff
  have germ : Spec.map (CommRingCat.ofHom (algebraMap A O)) ≫ aff.fromSpec =
      T.Y.fromSpecStalk y₁ := aff.fromSpecStalk_eq_fromSpecStalk mem
  have : IsScalarTower R A O := by
    have eq : CommRingCat.ofHom (algebraMap R O) =
        CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom (algebraMap A O) := by
      apply Spec.map_injective
      rw [Spec.map_comp, base, ← Category.assoc, germ, halg₁]
    exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom eq)
  -- The affine preimage on the generic fibre is the principal localization of A.
  let δ := specGenericFibreInclusion R K
  let j := pullback.fst T.f δ
  let g := pullback.snd T.f δ
  let V := j ⁻¹ᵁ W
  let B := Γ(pullback T.f δ, V)
  let : Algebra K B := g.sectionsAlgebra V
  let : Algebra A B := (j.appLE W V le_rfl).hom.toAlgebra
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨av, push⟩ := T.f.isAffineOpen_preimage_and_isPushout_of_isPullback g j
    (IsPullback.of_hasPullback T.f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) W aff
  have first : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ aff.fromSpec = av.fromSpec ≫ j :=
    IsAffineOpen.SpecMap_appLE_fromSpec j aff av le_rfl
  have second : Spec.map (CommRingCat.ofHom (algebraMap K B)) = av.fromSpec ≫ g :=
    Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp g av
  have : IsScalarTower R K B := by
    have eq : CommRingCat.ofHom (algebraMap R B) =
        CommRingCat.ofHom (algebraMap R K) ≫ CommRingCat.ofHom (algebraMap K B) := by
      apply Spec.map_injective
      rw [IsScalarTower.algebraMap_eq R A B, CommRingCat.ofHom_comp, Spec.map_comp,
        Spec.map_comp, base, ← Category.assoc, first, Category.assoc, second, Category.assoc]
      exact congrArg (av.fromSpec ≫ ·) (pullback.condition (f := T.f) (g := δ))
    exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom eq)
  have : IsLocalization.Away ϖ K :=
    isLocalizationAway_of_irreducible K
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ)
  have bc : Algebra.IsPushout R K A B := push
  have : IsLocalization.Away (algebraMap R A ϖ) B := by
    have loc := (Algebra.isLocalization_iff_isPushout (Submonoid.powers ϖ) K).mpr bc.symm
    change IsLocalization ((Submonoid.powers ϖ).map (algebraMap R A)) B at loc
    rwa [Submonoid.map_powers] at loc
  -- Identify the image chart with V. The morphism back into the fibre
  -- controls both coefficient towers and evaluation at arbitrary fields.
  let D := T.e.val ''ᵁ V
  let C := Γ(XK, D)
  have ad : IsAffineOpen D := av.image_of_isOpenImmersion T.e.val
  let iso : C ≅ B := T.e.val.appIso V
  let : Algebra K C := gK.sectionsAlgebra D
  let : Algebra A C := (iso.inv.hom.comp (algebraMap A B)).toAlgebra
  let : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  let changeChart : B ≃ₐ[A] C :=
    AlgEquiv.ofCommutes (e := iso.symm.commRingCatIsoToRingEquiv) (fun _ => rfl)
  have : IsLocalization.Away (algebraMap R A ϖ) C :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap R A ϖ)) changeChart
  let σ := Spec.map iso.inv ≫ av.fromSpec
  have image : σ ≫ T.e.val = ad.fromSpec := by
    have eq : Spec.map iso.hom ≫ ad.fromSpec = av.fromSpec ≫ T.e.val := by
      unfold iso
      rw [Scheme.Hom.appIso_hom']
      exact IsAffineOpen.SpecMap_appLE_fromSpec _ ad av _
    unfold σ
    rw [Category.assoc, ← eq, ← Category.assoc, ← Spec.map_comp,
      Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have proj : Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ aff.fromSpec = σ ≫ j := by
    change Spec.map (CommRingCat.ofHom (algebraMap A B) ≫ iso.inv) ≫ aff.fromSpec = _
    unfold σ
    rw [Spec.map_comp, Category.assoc, first, Category.assoc]
  let : SMul K C := (inferInstance : Algebra K C).toSMul
  let : SMul R C := (inferInstance : Algebra R C).toSMul
  have towerC : IsScalarTower R K C := by
    have field : Spec.map (CommRingCat.ofHom (algebraMap K C)) = ad.fromSpec ≫ gK :=
      Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp gK ad
    have eq : CommRingCat.ofHom (algebraMap R C) =
        CommRingCat.ofHom (algebraMap R K) ≫ CommRingCat.ofHom (algebraMap K C) := by
      apply Spec.map_injective
      rw [IsScalarTower.algebraMap_eq R A C, CommRingCat.ofHom_comp, Spec.map_comp,
        Spec.map_comp, base, ← Category.assoc, proj, Category.assoc, field, ← image,
        Category.assoc σ T.e.val, T.e.property, Category.assoc]
      exact congrArg (σ ≫ ·) (pullback.condition (f := T.f) (g := δ))
    exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom eq)
  obtain ⟨v, hv, frame⟩ := frameCoordinates gK hω ad
  have span : Submodule.span C {v} = ⊤ :=
    (Submodule.span_singleton_eq_top_iff _ _).mpr frame.surjective
  obtain ⟨b', w, m, _, formula⟩ :=
    @TopFormOrder.exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_span_singleton_eq_top
      R K A C O _ _ _ ϖ _ _ _ _ _ _ _ _ towerC _ d basis v span
        _ _ _ _ _ P.primeCompl _ ne prime
  have evaluate : ∀ (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F]
        [Algebra K F]
        [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
        (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
        (_ : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
        (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
          (schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
                SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk
                  y₁)))) T.f))
            T.e).val)
        (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
        (_ : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE
          le_top).op ω),
        let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
        TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
          (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
              algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ m) •
            TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
              (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b') := by
    intro F _ _ _ _ _ _ U hU _ hKU hx ωU hωU
    let p := pointGenericFibre (K := K) (K' := F)
      (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O))) T.f)
    let point := schemeHomOverComp p T.e
    let t := IsLocalRing.closedPoint F
    have eq : p.val ≫ j = Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫
        T.Y.fromSpecStalk y₁ := pointGenericFibre_coe_comp_fst _
    have lands : point.val t ∈ D := by
      refine ⟨p.val t, ?_, rfl⟩
      change j (p.val t) ∈ W
      have gen : j (p.val t) ∈ Set.range (T.Y.fromSpecStalk y₁).base := by
        change (p.val ≫ j) t ∈ _
        rw [eq]
        exact ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at gen
      exact gen.mem_open W.is_open' mem
    obtain ⟨eval, scalar, triangle⟩ := evaluateSections gK point.val point.property ad lands
    let : Algebra A F := ((algebraMap O F).comp (algebraMap A O)).toAlgebra
    have : IsScalarTower A O F := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq A O F, RingHom.comp_assoc,
        ← IsScalarTower.algebraMap_eq R A O, ← IsScalarTower.algebraMap_eq R O F])
    have lift : Spec.map (CommRingCat.ofHom (algebraMap C F)) ≫ σ = p.val := by
      rw [← cancel_mono T.e.val, Category.assoc, image]
      exact triangle
    have : IsScalarTower A C F := by
      apply IsScalarTower.of_algebraMap_eq'
      apply ringHom_eq_of_specMap_comp_fromSpec aff
      rw [IsScalarTower.algebraMap_eq A O F, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
        Spec.map_comp, Spec.map_comp, Category.assoc, germ, Category.assoc, proj,
        ← Category.assoc, lift]
      exact eq.symm
    refine (gK.topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq d ω F U hU hKU
      D ad scalar (hx.trans triangle.symm) ωU hωU v hv).trans ?_
    exact formula F
  have norm := specializationExponent ϖ hϖ K T y₁ hgen halg₁ b' w m evaluate
  subst m
  exact ⟨b', w, evaluate L U hU hKU hx ωU hωU⟩

end NeronModelInfra.ComponentReading

end

section

namespace AbelianVarieties.NOSProofs.ComponentOrderComparison

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian

universe u

open _root_.NeronModelInfra.TopFormOrder

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
  {d : ℕ} [SmoothOfRelativeDimension d gK]
  {ω : Γ(gK.topDifferentials d, ⊤)}

theorem _root_.NeronModelInfra.ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes
    (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).val ≫ T'.e.val =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).val ≫ T.e.val)
    (hgen : T'.y ⤳ u.val.base ⟨T.y, hyW⟩) :
    T'.n ≤ T.n ∧
    (T.n = T'.n → u.val.base ⟨T.y, hyW⟩ = T'.y ∧
      ∃ (W' : T.Y.Opens) (hW' : W' ≤ W), T.y ∈ W' ∧ IsOpenImmersion (T.Y.homOfLE hW' ≫ u.val)) := by
  let x : (W : Scheme.{u}) := ⟨T.y, hyW⟩
  let y := u.val x
  let A := T'.Y.presheaf.stalk y
  let B := T.Y.presheaf.stalk T.y
  let C := (W : Scheme.{u}).presheaf.stalk x
  let L := FractionRing B
  let e : C ≃+* B := (W.stalkIso x).commRingCatIsoToRingEquiv
  let m := u.val.stalkMap x ≫ (W.stalkIso x).hom
  let : Algebra R B := T.algebra
  let : Algebra K L := T.algebraK
  let : Algebra R A := stalkAlgebra T'.f y
  let : Algebra A B := m.hom.toAlgebra
  let : Algebra A L := ((algebraMap B L).comp m.hom).toAlgebra
  have : Smooth T.f := T.smooth
  have : Smooth T'.f := T'.smooth
  have : IsScalarTower R K L := T.isScalarTower
  open ComponentReading in
  obtain ⟨dom, _, tower, frac⟩ :=
    isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq
      K T T' W hyW u hu
  let : SMul B L := (inferInstance : Algebra B L).toSMul
  let : SMul A L := (inferInstance : Algebra A L).toSMul
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' (R := A) (S := B) (A := L) rfl
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq A B L, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R A B, ← IsScalarTower.algebraMap_eq R B L])
  have alg : T'.Y.fromSpecStalk y ≫ T'.f = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra T'.f y
  have closed : T'.f y = IsLocalRing.closedPoint R := by
    change (u.val ≫ T'.f) x = _
    rw [u.property]
    exact T.hy
  let : Algebra K Γ(XK, T.U) := gK.sectionsAlgebra T.U
  let : Algebra Γ(XK, T.U) L := T.algebraU
  have : IsScalarTower K Γ(XK, T.U) L := T.isScalarTowerU
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨basis, unit, form⟩ :=
    ComponentReading.exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
      p hp.maximalIdeal_eq K hω T' y closed hgen alg L T.U T.hU T.isScalarTowerU (by
        let a := pointGenericFibre (K := K) (K' := L)
          (⟨T.Y.fromSpecStalk T.y, T.halg⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) T.f)
        let b := pointGenericFibre (K := K) (K' := L)
          (⟨T'.Y.fromSpecStalk y, alg⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) T'.f)
        let q := Spec.map (CommRingCat.ofHom (algebraMap B L)) ≫
          Spec.map (W.stalkIso x).hom ≫ (W : Scheme.{u}).fromSpecStalk x
        rw [T.hx]
        symm
        refine MinimalComponentData.sharedChart u ⟨W.ι, rfl⟩ hu q b.val a.val ?_ ?_
        · unfold b q
          rw [pointGenericFibre_coe_comp_fst]
          change Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ T'.Y.fromSpecStalk y = _
          rw [IsScalarTower.algebraMap_eq A B L, CommRingCat.ofHom_comp, Spec.map_comp,
            Category.assoc, Category.assoc, Category.assoc]
          change _ ≫ Spec.map (u.val.stalkMap x ≫ (W.stalkIso x).hom) ≫
            T'.Y.fromSpecStalk (u.val x) = _
          rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
        · unfold a q
          rw [pointGenericFibre_coe_comp_fst, Category.assoc, Category.assoc]
          change _ = _ ≫ Spec.map (W.stalkIso x).hom ≫ (W : Scheme.{u}).fromSpecStalk x ≫ W.ι
          rw [← Scheme.SpecMap_stalkMap_fromSpecStalk W.ι (x := x), ← W.stalkIso_inv x,
            ← Category.assoc (Spec.map (W.stalkIso x).hom)]
          erw [← Spec.map_comp, Iso.inv_hom_id,
            Spec.map_id, Category.id_comp]
          rfl) T.ωU T.hωU
  obtain ⟨_, _, localMap, index⟩ :=
    isIndexOneExtension_stalk_of_smooth_of_forall_specializes T.f T.y T.hy T.hmax T.halg
  obtain ⟨le, equality⟩ :=
    le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
      R K A B L p hp.maximalIdeal_eq index.map_maximalIdeal d basis T.b T'.n unit
      (topFormMap K K Γ(XK, T.U) L d T.ωU) form
  have value : ord R K B d L (topFormMap K K Γ(XK, T.U) L d T.ωU) = T.n := by
    rw [T.ha]
    exact (integralTopForms_eq_span_and_ord_smul_of_basis R K B L d T.b).2
      T.a T.ha0 (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K B L d T.b).1
  refine ⟨le.trans_eq value, fun same => ?_⟩
  have : Algebra.FormallySmooth R B := formallySmooth_stalk_of_smooth T.f T.y T.halg
  have : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange
      (equality.mp (value.trans same))
  have : IsDomain C := MulEquiv.isDomain B e.toMulEquiv
  have : IsDiscreteValuationRing C :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  let : Algebra A C := (u.val.stalkMap x).hom.toAlgebra
  let : Algebra A (FractionRing C) :=
    ((algebraMap C (FractionRing C)).comp (u.val.stalkMap x).hom).toAlgebra
  let : SMul A (FractionRing C) := (inferInstance : Algebra A (FractionRing C)).toSMul
  let equiv : C ≃ₐ[A] B := AlgEquiv.ofCommutes (e := e) (fun _ => rfl)
  have fs : Algebra.FormallySmooth A C := Algebra.FormallySmooth.of_equiv equiv.symm
  let eFrac : FractionRing C ≃+* L := IsFractionRing.ringEquivOfRingEquiv e
  have commutes (r : A) : eFrac (algebraMap A (FractionRing C) r) = algebraMap A L r := by
    change eFrac (algebraMap C (FractionRing C) ((u.val.stalkMap x).hom r)) =
      algebraMap B L (e ((u.val.stalkMap x).hom r))
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing C) (L := L) e _
  let fracEquiv := AlgEquiv.ofCommutes (R := A) eFrac commutes
  have field : IsFractionRing A (FractionRing C) := IsFractionRing.of_algEquiv fracEquiv.symm
  have : IsLocallyNoetherian T'.Y := LocallyOfFiniteType.isLocallyNoetherian T'.f
  have : LocallyOfFiniteType (u.val ≫ T'.f) := by rw [u.property]; infer_instance
  have : LocallyOfFiniteType u.val := locallyOfFiniteType_of_comp u.val T'.f
  obtain ⟨ne, prime⟩ := Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint
    p hp.maximalIdeal_eq T'.f y closed alg
  obtain ⟨V, hx, openMap⟩ :=
    exists_isOpenImmersion_of_formallySmooth_stalk_of_isFractionRing_of_isDiscreteValuationRing
      u.val x (algebraMap R A p) ne prime field fs
  let t : (V : Scheme.{u}) := ⟨x, hx⟩
  obtain ⟨z, hz, image⟩ := Flat.generalizingMap (V.ι ≫ u.val)
    (show T'.y ⤳ (V.ι ≫ u.val) t from hgen)
  have special : T.f ((V.ι ≫ W.ι) z) = IsLocalRing.closedPoint R := by
    change (V.ι ≫ W.ι ≫ T.f) z = _
    rw [← u.property, ← Category.assoc, Scheme.Hom.comp_apply, image]
    exact T'.hy
  have eq : z = t := (V.ι ≫ W.ι).isOpenEmbedding.injective
    (T.hmax _ (hz.map (V.ι ≫ W.ι).continuous) special)
  let D := W.ι ''ᵁ V
  have sub : D ≤ W := by rintro _ ⟨w, _, rfl⟩; exact w.property
  refine ⟨by subst z; exact image, D, sub, ⟨x, hx, rfl⟩, ?_⟩
  have factor : T.Y.homOfLE sub = (W.ι.isoImage V).inv ≫ V.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.homOfLE_ι]
  rw [factor, Category.assoc]
  infer_instance

end AbelianVarieties.NOSProofs.ComponentOrderComparison
end
