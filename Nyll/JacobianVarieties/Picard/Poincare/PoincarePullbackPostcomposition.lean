/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackPostCompIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange

/-! # Postcomposition and pullback of the Poincaré bundle -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.PoincarePullbackHom.K6H8
export JacobianVarieties.Picard.Proofs.PoincareRigidify.K6H8
  (isoOfPullbackIso' nonempty_rigidify_iso_self')
end JacobianVarieties.Picard.Proofs.PoincarePullbackHom.K6H8

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.PoincarePullbackHom.K6H8 in
theorem nonempty_poincare_pullbackAlong_postComp_pullbackHom_iso_pullback_of_rigidify
    {R : Type u} [CommRing R] {X : Scheme.{u}} (cX : X ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) cX)
    (D : RelativePic0Designation R cX) (hrep : RepresentsRelSubPic cX ε (algEquivZeroCut cX ε) D)
    (k : Type u) [Field k] [Algebra R k]
    (hreps : RepresentsRelSubPic (baseChange R cX k) (sectionBaseChange k ε)
      (algEquivZeroCut (baseChange R cX k) (sectionBaseChange k ε)) (D.baseChange k))
    (hPk : Nonempty (hreps.poincare.L ≅ (BaseChange.ofR cX ε k
      (hrep.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R k), pullback.condition⟩)).L))
    {C₁ : Scheme.{u}} (c₁ : C₁ ⟶ Spec (CommRingCat.of k)) (i₁ : SchemeHomOver c₁ (baseChange R cX
      k))
    (ε₁ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c₁) (hε₁ : ε₁.val ≫ i₁.val =
      (sectionBaseChange k
      ε).val)
    (D₁ : RelativePic0Designation k c₁) (hrep₁ : RepresentsRelSubPic c₁ ε₁ (algEquivZeroCut c₁ ε₁)
      D₁)
    {B : Type u} [CommRing B] (ρ : R →+* B) (πk : B →+* k) (hAlgk : algebraMap R k = πk.comp ρ)
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) D.toBase)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (D.baseChange k).toBase)
    (hya : y.val ≫ pullback.fst D.toBase (specMap R k) = Spec.map (CommRingCat.ofHom πk) ≫ a.val)
    (N : (pullback cX (Spec.map (CommRingCat.ofHom ρ))).Modules) (hN : Scheme.Modules.IsInvertible
      N)
    (isoA : (hrep.poincare.pullbackAlong a).L ≅
      Scheme.Modules.rigidify (rigSection cX (Spec.map (CommRingCat.ofHom ρ)) ε) (pullback.snd cX
        (Spec.map (CommRingCat.ofHom ρ))) N) :
    let ψ : SchemeHomOver (𝟙 _ ≫ specMap R k) (Spec.map (CommRingCat.ofHom ρ)) :=
      ⟨Spec.map (CommRingCat.ofHom πk), by
        rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hAlgk]⟩
    Nonempty ((hrep₁.poincare.pullbackAlong
        (postComp (RepresentsRelSubPic.pullbackHom i₁.val i₁.property hε₁ hreps hrep₁) y)).L ≅
      (Scheme.Modules.pullback
        (curveChange i₁.val i₁.property (𝟙 _) ≫ (BaseChange.κ cX k
          (𝟙 _)).hom ≫ baseChangeSnd cX ψ)).obj N)
          := by
  intro ψ
  let k₀ := (BaseChange.κ cX k (𝟙 _)).hom
  let p := curveChange i₁.val i₁.property (𝟙 _)
  let pr : SchemeHomOver ((D.baseChange k).toBase ≫ specMap R k) D.toBase :=
    ⟨pullback.fst D.toBase (specMap R k), pullback.condition⟩
  have factor : postComp pr (BaseChange.overR k y) = postComp a ψ := Subtype.ext hya
  have over := Stacks.Cech.pullbackSquareIso _ _ _ _
    (BaseChange.baseChangeSnd_κ_hom cX k y) (hrep.poincare.pullbackAlong pr).L
  have spec := nonempty_poincare_pullbackAlong_postComp_iso_pullback_of_rigidify_of_field
    cX ε D hrep ρ _ ψ a N hN isoA
  let comparison : (hreps.poincare.pullbackAlong y).L ≅
      (Scheme.Modules.pullback (k₀ ≫ baseChangeSnd cX ψ)).obj N :=
    (Scheme.Modules.pullback (baseChangeSnd (baseChange R cX k) y)).mapIso hPk.some ≪≫ over ≪≫
      (Scheme.Modules.pullback k₀).mapIso
        ((hrep.poincare.pullbackAlongPullbackAlongIso pr (BaseChange.overR k y)) ≪≫
          eqToIso (congrArg (fun z : SchemeHomOver (𝟙 _ ≫ specMap R k) D.toBase =>
            (hrep.poincare.pullbackAlong z).L) factor) ≪≫ spec.some) ≪≫
      (Scheme.Modules.pullbackComp k₀ _).app N
  have act := nonempty_poincare_pullbackAlong_schemeHomOverComp_pullbackHom_iso_rigidify
    i₁.val i₁.property hε₁ hreps hrep₁ (𝟙 _) y
  exact ⟨act.some ≪≫ (nonempty_rigidify_iso_self' (rigSection c₁ (𝟙 _) ε₁)
      (pullback.snd c₁ (𝟙 _)) _ ((hreps.poincare.pullbackAlong y).isInvertible.pullback p)).some ≪≫
    (Scheme.Modules.pullback p).mapIso comparison ≪≫ (Scheme.Modules.pullbackComp p _).app N⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
