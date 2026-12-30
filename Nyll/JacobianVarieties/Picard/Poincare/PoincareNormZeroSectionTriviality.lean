/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackCompIsoRigidifyNorm
public import Nyll.SchemeTheory.Normalization.Normal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleUniquePullbackMapEq
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

/-! # Triviality of the normalized Poincaré bundle on the zero section -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.RelPicard.NormChange

namespace JacobianVarieties.Picard.Proofs.NormZeroSection.AlgebraicGeometry.ZeroSectionTriv

section Squares

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {c' : C' ⟶ Spec (CommRingCat.of R)} (f : C' ⟶ C) (hf : f ≫ c = c')

/-- The slice of the family over the given section. -/
noncomputable def sliceAt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ T) (hσ : σ ≫ t = 𝟙 _) :
    C ⟶ pullback c t :=
  inv (pullback.fst c (𝟙 _)) ≫ baseChangeSnd c (⟨σ, hσ⟩ : SchemeHomOver (𝟙 _) t)

theorem sliceProjection {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (z : SchemeHomOver (𝟙 _) t) :
    pullback.fst c (𝟙 _) ≫ sliceAt (c := c) t z.val z.property = baseChangeSnd c z := by
  unfold sliceAt
  rw [IsIso.hom_inv_id_assoc]

@[scoped simp] theorem sliceAt_fst {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ T)
    (hσ : σ ≫ t = 𝟙 _) : sliceAt (c := c) t σ hσ ≫ pullback.fst c t = 𝟙 C := by
  rw [sliceAt, Category.assoc, BaseChange.baseChangeSnd_fst', IsIso.inv_hom_id]

@[scoped simp] theorem sliceAt_snd {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ T)
    (hσ : σ ≫ t = 𝟙 _) : sliceAt (c := c) t σ hσ ≫ pullback.snd c t = c ≫ σ := by
  apply (cancel_epi (pullback.fst c (𝟙 _))).mp
  have eq := sliceProjection (c := c) t ⟨σ, hσ⟩
  rw [← Category.assoc, eq, baseChangeSnd_snd, ← Category.assoc, pullback.condition,
    Category.comp_id]

theorem sliceAt_curveChange {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ T)
    (hσ : σ ≫ t = 𝟙 _) : sliceAt (c := c') t σ hσ ≫ curveChange f hf t = f ≫ sliceAt (c := c) t σ
      hσ := by
  let z : SchemeHomOver (𝟙 _) t := ⟨σ, hσ⟩
  apply (cancel_epi (pullback.fst c' (𝟙 _))).mp
  have w : pullback.fst c' (𝟙 _) ≫ f = curveChange f hf (𝟙 _) ≫ pullback.fst c (𝟙 _) :=
    (cartesian c c' (𝟙 _) f hf).w
  rw [← Category.assoc, sliceProjection (c := c') t z, ← Category.assoc, w, Category.assoc,
    sliceProjection (c := c) t z]
  exact (curveChange_baseChangeSnd f hf z).symm

theorem isPullback_sliceAt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ T)
    (hσ : σ ≫ t = 𝟙 _) :
    IsPullback (sliceAt (c := c') t σ hσ) f (curveChange f hf t) (sliceAt (c := c) t σ hσ) := by
  refine IsPullback.of_right ?_ (sliceAt_curveChange f hf t σ hσ) (cartesian c c' t f hf)
  rw [sliceAt_fst, sliceAt_fst]
  exact IsPullback.id_horiz f

end Squares

theorem extendUnit {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L)
    (V : X.Opens) (big : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V)
    (e : (Scheme.Modules.pullback V.ι).obj L ≅ 𝟙_ V.toScheme.Modules) :
    Nonempty (L ≅ 𝟙_ X.Modules) := by
  let i := e ≪≫ (Scheme.Modules.pullbackUnitIso V.ι).symm
  have extend :=
    Scheme.Modules.IsInvertible.existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk
    (fun x : X => ⟨inferInstance, normal x⟩) V big line (Scheme.Modules.IsInvertible.unit X) i.hom
  obtain ⟨g, hg, _⟩ := extend.1
  have : IsIso g := extend.2 g hg (Iso.isIso_hom i)
  exact ⟨asIso g⟩

theorem nonempty_iso_unit_of_slice
    (R : Type) [CommRing R] [IsLocalRing R]
    {C C' : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of R)) (c' : C' ⟶ Spec (CommRingCat.of R))
    [IsIntegral C] [IsLocallyNoetherian C] (hCnorm : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk
      x))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (π₁ π₂ : SchemeHomOver c' c) [IsFinite π₂.val] [Surjective π₂.val]
    (D : RelativePic0Designation R c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (Nm : ∀ ⦃X Y : Scheme.{0}⦄, (X ⟶ Y) → X.Modules → Y.Modules)
    (h0 : ∀ L : (pullback c' D.toBase).Modules, Scheme.Modules.IsInvertible L →
      Scheme.Modules.IsInvertible (Nm (curveChange π₂.val π₂.property D.toBase) L))
    (he : ∀ (W : (pullback c D.toBase).Opens) (d : ℕ),
      Flat ((curveChange π₂.val π₂.property D.toBase) ∣_ W)
      → LocallyOfFinitePresentation ((curveChange π₂.val π₂.property D.toBase) ∣_ W) →
          (∀ y : W, ((curveChange π₂.val π₂.property D.toBase) ∣_ W).finrank y = d) →
          ∀ L : (pullback c' D.toBase).Modules, Scheme.Modules.IsInvertible L →
            Nonempty ((Scheme.Modules.pullback W.ι).obj (Nm
              (curveChange π₂.val π₂.property D.toBase) L) ≅
              Scheme.Modules.normModule ((curveChange π₂.val π₂.property D.toBase) ∣_ W) d
                ((Scheme.Modules.pullback
                  ((curveChange π₂.val π₂.property D.toBase) ⁻¹ᵁ W).ι).obj L)))
    (V : C.Opens) (d : ℕ) [Flat (π₂.val ∣_ V)] [LocallyOfFinitePresentation (π₂.val ∣_ V)]
    (hrk : ∀ y : V, (π₂.val ∣_ V).finrank y = d)
    (hVcodim : ∀ x : C, ringKrullDim (C.presheaf.stalk x) ≤ 1 → x ∈ V) :
    Nonempty ((Scheme.Modules.pullback (ZeroSectionTriv.sliceAt (c := c) D.toBase D.zeroSection
      D.zeroSection_toBase)).obj (Nm (curveChange π₂.val π₂.property D.toBase)
        ((Scheme.Modules.pullback
      (curveChange π₁.val π₁.property D.toBase)).obj hD.poincare.L)) ≅ 𝟙_ C.Modules) := by
  let z : SchemeHomOver (𝟙 _) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
  let j := sliceAt (c := c) D.toBase z.val z.property
  let j' := sliceAt (c := c') D.toBase z.val z.property
  let f := curveChange π₁.val π₁.property D.toBase
  let L := (Scheme.Modules.pullback f).obj hD.poincare.L
  have invL := hD.poincare.isInvertible.pullback f
  let r := pullback.fst c (𝟙 _)
  let trivial : (Scheme.Modules.pullback j).obj hD.poincare.L ≅ 𝟙_ C.Modules :=
    ((Scheme.Modules.pullbackComp (inv r) (baseChangeSnd c z)).app hD.poincare.L).symm ≪≫
      (Scheme.Modules.pullback (inv r)).mapIso hD.zero.some ≪≫ Scheme.Modules.pullbackUnitIso
        (inv r)
  have slice : (Scheme.Modules.pullback j').obj L ≅ 𝟙_ C'.Modules :=
    Stacks.Cech.pullbackSquareIso j f π₁.val j'
      (sliceAt_curveChange π₁.val π₁.property D.toBase z.val z.property) hD.poincare.L ≪≫
      (Scheme.Modules.pullback π₁.val).mapIso trivial ≪≫ Scheme.Modules.pullbackUnitIso π₁.val
  have deg : Degree (π₂.val ∣_ V) d :=
    ⟨MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_morphismRestrict π₂.val V).flip
      inferInstance, inferInstance, inferInstance, hrk⟩
  let W := (pullback.fst c D.toBase) ⁻¹ᵁ V
  have family := degreeOverOpen (cartesian c c' D.toBase π₂.val π₂.property) deg
  have inside : Set.range (V.ι ≫ j).base ⊆ (W : Set ↥(pullback c D.toBase)) := by
    rintro _ ⟨v, rfl⟩
    change ((V.ι ≫ sliceAt (c := c) D.toBase z.val z.property) ≫ pullback.fst c D.toBase).base v ∈ V
    rw [Category.assoc, sliceAt_fst, Category.comp_id]
    exact v.property
  let a := (π₂.val ⁻¹ᵁ V).ι
  have outer := (isPullback_morphismRestrict π₂.val V).flip.paste_horiz
    (isPullback_sliceAt π₂.val π₂.property D.toBase z.val z.property)
  have model := he W d family.flat family.fp family.rank L invL
  have localNorm := specializeOpen outer W inside family invL model
    (((Scheme.Modules.pullbackComp a j').app L).symm ≪≫ (Scheme.Modules.pullback a).mapIso slice ≪≫
      Scheme.Modules.pullbackUnitIso a)
  exact extendUnit hCnorm ((h0 L invL).pullback j) V hVcodim
    ((Scheme.Modules.pullbackComp V.ι j).app _ ≪≫ localNorm.some ≪≫ deg.unit.some)

end JacobianVarieties.Picard.Proofs.NormZeroSection.AlgebraicGeometry.ZeroSectionTriv

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormZeroSection.AlgebraicGeometry.ZeroSectionTriv in
theorem nonempty_pullback_zeroSection_norm_pullback_poincare_iso_unit_of_mem_of_ringKrullDim_le_one
    (R : Type) [CommRing R] [IsLocalRing R]
    {C C' : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of R)) (c' : C' ⟶ Spec (CommRingCat.of R))
    [IsIntegral C] [IsLocallyNoetherian C] (hCnorm : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk
      x))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (π₁ π₂ : SchemeHomOver c' c) [IsFinite π₂.val] [Surjective π₂.val]
    (D : RelativePic0Designation R c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [IsIntegral ↑(pullback c' D.toBase)] [IsIntegral ↑(pullback c D.toBase)]
    (hnorm : ∀ U : (pullback c D.toBase).Opens, IsAffineOpen U →
      IsIntegrallyClosed Γ(pullback c D.toBase, U))
    [LocallyOfFiniteType D.toBase]
    (Nm : ∀ ⦃X Y : Scheme.{0}⦄, (X ⟶ Y) → X.Modules → Y.Modules)
    (hNm :
      ∀ ⦃X Y : Scheme.{0}⦄ (π : X ⟶ Y) [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y],
        (∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) →
        (∀ L : X.Modules, Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible (Nm π L)) ∧
        (∀ L L' : X.Modules, Scheme.Modules.IsInvertible L → Nonempty (L ≅ L') →
          Nonempty (Nm π L ≅ Nm π L')) ∧
        (∀ L L' : X.Modules, Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible L' →
          Nonempty (Nm π (L ⊗ L') ≅ Nm π L ⊗ Nm π L')) ∧
        Nonempty (Nm π (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules) ∧
        (∀ ⦃X' Y' : Scheme.{0}⦄ (g : Y' ⟶ Y) (π' : X' ⟶ Y') (g' : X' ⟶ X), IsPullback g' π' π g →
          ∀ [Flat g] [IsIntegral X'] [IsIntegral Y'],
          (∀ U : Y'.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y', U)) →
          ∀ L : X.Modules, Scheme.Modules.IsInvertible L →
            Nonempty ((Scheme.Modules.pullback g).obj (Nm π L) ≅
              Nm π' ((Scheme.Modules.pullback g').obj L))) ∧
        (∀ (V : Y.Opens) (d : ℕ), Flat (π ∣_ V) → LocallyOfFinitePresentation (π ∣_ V) →
          (∀ y : V, (π ∣_ V).finrank y = d) →
          ∀ L : X.Modules, Scheme.Modules.IsInvertible L →
            Nonempty ((Scheme.Modules.pullback V.ι).obj (Nm π L) ≅
              Scheme.Modules.normModule (π ∣_ V) d ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L))))
    (hinv : Scheme.Modules.IsInvertible
      (Nm (curveChange π₂.val π₂.property D.toBase) ((Scheme.Modules.pullback
        (curveChange π₁.val π₁.property
        D.toBase)).obj hD.poincare.L)))
    (V : C.Opens) (d : ℕ) [Flat (π₂.val ∣_ V)] [LocallyOfFinitePresentation (π₂.val ∣_ V)]
    (hrk : ∀ y : V, (π₂.val ∣_ V).finrank y = d)
    (hVcodim : ∀ x : C, ringKrullDim (C.presheaf.stalk x) ≤ 1 → x ∈ V) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c
        (⟨D.zeroSection, D.zeroSection_toBase⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
          D.toBase))).obj
      (Nm (curveChange π₂.val π₂.property D.toBase) ((Scheme.Modules.pullback
        (curveChange π₁.val π₁.property
        D.toBase)).obj hD.poincare.L)) ≅
      SheafOfModules.unit (pullback c (𝟙 (Spec (CommRingCat.of R)))).ringCatSheaf) ∧
    Nonempty (((RigidifiedLineBundle.ofInvertible (ε := ε)
        (Nm (curveChange π₂.val π₂.property D.toBase) ((Scheme.Modules.pullback
          (curveChange π₁.val π₁.property
          D.toBase)).obj hD.poincare.L)) hinv).pullbackAlong
        ⟨D.zeroSection, D.zeroSection_toBase⟩).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 _)).L) := by
  have : IsFinite (curveChange π₂.val π₂.property D.toBase) :=
    isFinite_mapT c c' D.toBase π₂.val π₂.property
  have : Surjective (curveChange π₂.val π₂.property D.toBase) :=
    stable c c' D.toBase π₂.val π₂.property @Surjective inferInstance
  obtain ⟨lines, _, _, _, _, restrict⟩ := hNm (curveChange π₂.val π₂.property D.toBase) hnorm
  obtain ⟨triv⟩ := nonempty_iso_unit_of_slice R c c' hCnorm ε π₁ π₂ D hD Nm lines restrict
    V d hrk hVcodim
  let z : SchemeHomOver (𝟙 _) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
  let r := pullback.fst c (𝟙 _)
  let e := ((Scheme.Modules.pullbackComp r (sliceAt (c := c) D.toBase z.val z.property)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (sliceProjection (c := c) D.toBase z)).app _).symm ≪≫
      (Scheme.Modules.pullback r).mapIso triv ≪≫ Scheme.Modules.pullbackUnitIso r
  let unit := RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 _)
  exact ⟨⟨e⟩, ⟨(RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) z hinv).some
    ≪≫ Scheme.Modules.rigidifyMapIso (rigSection c (𝟙 _) ε) (pullback.snd c (𝟙 _)) e
    ≪≫ (RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified unit).some⟩⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
