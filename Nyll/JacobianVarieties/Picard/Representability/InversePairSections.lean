/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.UniqueHom
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.ChangeRigidification
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible

/-! # Forgetting a tensor factor pulled back from the test scheme -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.ChangeRigidification

noncomputable section

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {a b : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)}

/-- The correction by an arbitrary inverse gives the same class as the dual correction. -/
theorem twistNormalized (b : SchemeHomOver (𝟙 _) c) (M : RigidifiedLineBundle c a t) :
    Nonempty ((twist a b M).L ≅ (ofInvertible (ε := b) M.L M.isInvertible).L) :=
  ((M.isInvertible.pullback (rigSection c t b)).dual.2).map
    (twistIsoOfInverse a b M (rigCorrection b t M.L))

theorem normalizeBase (b : SchemeHomOver (𝟙 _) c) {L N : (pullback c t).Modules}
    (hL : Scheme.Modules.IsInvertible L) {Q : T.Modules} (hQ : Scheme.Modules.IsInvertible Q)
    (e : N ≅ L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj Q) :
    Nonempty (Scheme.Modules.rigidify (rigSection c t b) (pullback.snd c t) N ≅
      (ofInvertible (ε := b) L hL).L) :=
  (nonempty_ofInvertible_pullbackSnd_tensor_iso (ε := b) hQ hL).map fun i =>
    Scheme.Modules.rigidifyMapIso (rigSection c t b) (pullback.snd c t) (e ≪≫ β_ _ _) ≪≫ i

/-- If either line differs from the other by a base line their normalizations agree. -/
theorem twistCompare (M : RigidifiedLineBundle c a t) (N : RigidifiedLineBundle c b t)
    {Q : T.Modules} (hQ : Scheme.Modules.IsInvertible Q)
    (e : N.L ≅ M.L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj Q) :
    Nonempty ((twist a b M).L ≅ N.L) := by
  obtain ⟨i⟩ := normalizeBase b M.isInvertible hQ e
  exact ⟨(twistNormalized b M).some ≪≫ i.symm ≪≫
    (nonempty_ofInvertible_iso_of_rigidified N).some⟩

theorem untwist (M : RigidifiedLineBundle c a t) (N : RigidifiedLineBundle c b t)
    {Q : T.Modules} (hQ : Scheme.Modules.IsInvertible Q)
    (e : M.L ≅ N.L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj Q) :
    Nonempty ((twist a b M).L ≅ N.L) := by
  obtain ⟨i⟩ := normalizeBase b N.isInvertible hQ e
  exact ⟨(twistNormalized b M).some ≪≫ i ≪≫ (nonempty_ofInvertible_iso_of_rigidified N).some⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

/-- A composite fixing the universal class fixes the identity point. -/
theorem inverseAtUniversal {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} {P : SubPicCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P D) {Y : Scheme.{u}} {y : Y ⟶ Spec (.of R)}
    (f : SchemeHomOver D.toBase y) (g : SchemeHomOver y D.toBase)
    {z : SchemeHomOver D.toBase y} {N : RigidifiedLineBundle c ε D.toBase} {m : P.P D.toBase N}
    (first : postComp f (h.classify D.toBase h.poincare h.poincare_mem) = z)
    (second : postComp g z = h.classify D.toBase N m)
    (e : Nonempty (N.L ≅ h.poincare.L)) : f.val ≫ g.val = 𝟙 D.P := by
  have atId := h.classify_unique _ _ h.poincare_mem (schemeHomOverId D.toBase)
    ⟨h.poincare.pullbackAlongIdIso⟩
  have fixed := (congrArg (postComp g) first).trans
    (second.trans (h.classifyOfIso _ _ _ m h.poincare_mem e))
  rw [← atId] at fixed
  simpa only [postComp, schemeHomOverId_coe, Category.id_comp] using congrArg Subtype.val fixed

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

namespace JacobianVarieties.Picard.Proofs.InversePairSections.Sub2c

section Rep

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  (ε₁ ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
  {D₁ D₂ : RelativePic0Designation R c}
  (h₁ : RepresentsRelSubPic c ε₁ (algEquivZeroCut c ε₁) D₁)
  (h₂ : RepresentsRelSubPic c ε₂ (algEquivZeroCut c ε₂) D₂)

theorem exists_theta :
    ∃ θ : SchemeHomOver D₁.toBase D₂.toBase,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε₁ t)
        (hM : FibrewiseAlgEquivZero M),
        postComp θ (h₁.classify t M hM) =
          h₂.classify t (twist ε₁ ε₂ M)
            (twist_cut ε₁ ε₂ t M hM) :=
  (RepresentsRelSubPic.existsUnique_hom_of_transform h₂ h₁ (fun _ M => twist ε₁ ε₂ M)
    (fun t => twist_congr ε₁ ε₂ t) (fun ψ => twist_natural ε₁ ε₂ ψ)
    (fun t => twist_cut ε₁ ε₂ t)).exists

end Rep

section Comp

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  (ε₁ ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)

theorem twist_twist {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : RigidifiedLineBundle c ε₁ t) :
    Nonempty ((twist ε₂ ε₁
      (twist ε₁ ε₂ M)).L ≅ M.L) :=
  RigidifiedLineBundle.untwist (twist ε₁ ε₂ M) M (qinv_isInvertible ε₁ ε₂ M) (Iso.refl _)

end Comp

section Assembly

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}

theorem comp_eq_id (ε₁ ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D₁ D₂ : RelativePic0Designation R c}
    (h₁ : RepresentsRelSubPic c ε₁ (algEquivZeroCut c ε₁) D₁)
    (h₂ : RepresentsRelSubPic c ε₂ (algEquivZeroCut c ε₂) D₂)
    (θ : SchemeHomOver D₁.toBase D₂.toBase)
    (hθ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε₁ t)
        (hM : FibrewiseAlgEquivZero M),
        postComp θ (h₁.classify t M hM) = h₂.classify t
          (twist ε₁ ε₂ M)
          (twist_cut ε₁ ε₂ t M hM))
    (θ' : SchemeHomOver D₂.toBase D₁.toBase)
    (hθ' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε₂ t)
        (hM : FibrewiseAlgEquivZero M),
        postComp θ' (h₂.classify t M hM) = h₁.classify t
          (twist ε₂ ε₁ M)
          (twist_cut ε₂ ε₁ t M hM)) :
    θ.val ≫ θ'.val = 𝟙 D₁.P :=
  h₁.inverseAtUniversal θ θ' (hθ _ _ h₁.poincare_mem)
    (hθ' _ _ (twist_cut ε₁ ε₂ _ _ h₁.poincare_mem)) (twist_twist ε₁ ε₂ h₁.poincare)

end Assembly

end JacobianVarieties.Picard.Proofs.InversePairSections.Sub2c

open JacobianVarieties.Picard.Proofs.InversePairSections.Sub2c in
theorem _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.exists_inverse_pair_of_sections
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    (ε ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D D' : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c ε' (algEquivZeroCut c ε') D') :
    ∃ (θ : SchemeHomOver D.toBase D'.toBase) (θ' : SchemeHomOver D'.toBase D.toBase),
      θ.val ≫ θ'.val = 𝟙 D.P ∧ θ'.val ≫ θ.val = 𝟙 D'.P ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle c ε' t) (hN : FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ M.L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj Q) →
        postComp θ (h.classify t M hM) = h'.classify t N hN := by
  obtain ⟨f, hf⟩ := exists_theta ε ε' h h'
  obtain ⟨g, hg⟩ := exists_theta ε' ε h' h
  refine ⟨f, g, comp_eq_id ε ε' h h' f hf g hg, comp_eq_id ε' ε h' h g hg f hf, ?_⟩
  intro T t M m N n Q hQ e
  exact (hf t M m).trans (h'.classifyOfIso _ _ _ _ n
    (RigidifiedLineBundle.twistCompare M N hQ e.some))

attribute [-simp]
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec
  AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk
  AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe
  GoodReductionJacobian.relativeGroupLawOfGrpObj_inv
  GoodReductionJacobian.relativeGroupLawOfGrpObj_mul
  GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe
  GoodReductionJacobian.relativeGroupLawOfGrpObj_one
  GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left
  NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right
  NeronModelInfra.schemeHomOverId_coe NeronModelInfra.schemeHomOverComp_coe
