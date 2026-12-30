/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityFlatMulFstSnd
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPullbackMulIso
public import Nyll.JacobianVarieties.Picard.BaseChange.IsPullbackBaseChangeSndCurveChange
public import Nyll.JacobianVarieties.Picard.Poincare.PullbackPoint
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRigidify
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

/-! # Multiplication and the norm of the Poincaré bundle -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.RelPicard.NormChange

namespace JacobianVarieties.Picard.Proofs.NormTensorMultiplication.ModularCurve.PrimBody

variable {R : Type} [CommRing R] {C C' : Scheme.{0}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}

/-- A comparison at a pair of points propagates along any map of test schemes. -/
theorem productAt {ε : SchemeHomOver (𝟙 _) c} {A T U : Scheme.{0}}
    {a : A ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)} {s : U ⟶ Spec (.of R)}
    (G : RelativeGroupLaw R a) (M : RigidifiedLineBundle c ε a)
    (i j : SchemeHomOver t a) (b : SchemeHomOver s t)
    (cmp : Nonempty ((M.pullbackAlong (G.mul t i j)).L ≅
      (M.pullbackAlong i).L ⊗ (M.pullbackAlong j).L)) :
    Nonempty ((M.pullbackAlong (G.mul s (postComp i b) (postComp j b))).L ≅
      (M.pullbackAlong (postComp i b)).L ⊗ (M.pullbackAlong (postComp j b)).L) := by
  have natural : postComp (G.mul t i j) b = G.mul s (postComp i b) (postComp j b) :=
    G.mul_natural t s b.val b.property i j
  rw [← natural]
  let p := baseChangeSnd c b
  exact ⟨(M.pullbackAlongPullbackAlongIso _ b).symm ≪≫
    (Scheme.Modules.pullback p).mapIso cmp.some ≪≫
    Scheme.Modules.pullbackTensorObjIso p _ _ ≪≫
    (M.pullbackAlongPullbackAlongIso i b ⊗ᵢ M.pullbackAlongPullbackAlongIso j b)⟩

/-- Normalize a comparison between the pullback at a product and the tensor
of the two individual pullbacks. -/
theorem normalizeProduct {ε : SchemeHomOver (𝟙 _) c} {A T : Scheme.{0}}
    {a : A ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)}
    {L : (pullback c a).Modules} (inv : Scheme.Modules.IsInvertible L)
    (m i j : SchemeHomOver t a)
    (cmp : (Scheme.Modules.pullback (baseChangeSnd c m)).obj L ≅
      (Scheme.Modules.pullback (baseChangeSnd c i)).obj L ⊗
        (Scheme.Modules.pullback (baseChangeSnd c j)).obj L) :
    let M := RigidifiedLineBundle.ofInvertible (ε := ε) L inv
    Nonempty ((M.pullbackAlong m).L ≅ (M.pullbackAlong i).L ⊗ (M.pullbackAlong j).L) := by
  let atPoint (g : SchemeHomOver t a) :=
    (RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) g inv).some
  exact ⟨atPoint m ≪≫ Scheme.Modules.rigidifyMapIso (rigSection c t ε) (pullback.snd c t) cmp ≪≫
    (RigidifiedLineBundle.nonempty_ofInvertible_tensor_iso (ε := ε)
      (inv.pullback (baseChangeSnd c i)) (inv.pullback (baseChangeSnd c j))).some ≪≫
    ((atPoint i).symm ⊗ᵢ (atPoint j).symm)⟩

end JacobianVarieties.Picard.Proofs.NormTensorMultiplication.ModularCurve.PrimBody

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormTensorMultiplication.ModularCurve.PrimBody in
theorem nonempty_pullbackAlong_mul_iso_tensor_ofInvertible_norm_pullback_poincare
    (R : Type) [CommRing R]
    {C C' : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of R)) (c' : C' ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (π₁ π₂ : SchemeHomOver c' c) [IsFinite π₂.val] [Surjective π₂.val]
    (D : RelativePic0Designation R c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [IsIntegral ↑(pullback c' D.toBase)] [IsIntegral ↑(pullback c D.toBase)]
    (hnorm : ∀ U : (pullback c D.toBase).Opens, IsAffineOpen U →
      IsIntegrallyClosed Γ(pullback c D.toBase, U))
    [Flat D.toBase] [LocallyOfFiniteType D.toBase]
    [IsIntegral ↑(pullback c' (pullback.fst D.toBase D.toBase ≫ D.toBase))]
    [IsIntegral ↑(pullback c (pullback.fst D.toBase D.toBase ≫ D.toBase))]
    (hnorm₂ : ∀ U : (pullback c (pullback.fst D.toBase D.toBase ≫ D.toBase)).Opens, IsAffineOpen U →
      IsIntegrallyClosed Γ(pullback c (pullback.fst D.toBase D.toBase ≫ D.toBase), U))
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
    {T : Scheme.{0}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D.toBase) :
    Nonempty (((RigidifiedLineBundle.ofInvertible (ε := ε) (Nm
      (curveChange π₂.val π₂.property D.toBase)
      ((Scheme.Modules.pullback (curveChange π₁.val π₁.property D.toBase)).obj hD.poincare.L))
      hinv).pullbackAlong
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut _ _) hD).mul s x y)).L ≅
      (((RigidifiedLineBundle.ofInvertible (ε := ε) (Nm (curveChange π₂.val π₂.property D.toBase)
        ((Scheme.Modules.pullback (curveChange π₁.val π₁.property D.toBase)).obj hD.poincare.L))
        hinv).pullbackAlong x).tensor
        ((RigidifiedLineBundle.ofInvertible (ε := ε) (Nm (curveChange π₂.val π₂.property D.toBase)
          ((Scheme.Modules.pullback (curveChange π₁.val π₁.property D.toBase)).obj hD.poincare.L))
          hinv).pullbackAlong y)).L) := by
  let t := pullback.fst D.toBase D.toBase ≫ D.toBase
  let i : SchemeHomOver t D.toBase := ⟨pullback.fst D.toBase D.toBase, rfl⟩
  let j : SchemeHomOver t D.toBase := ⟨pullback.snd D.toBase D.toBase, pullback.condition.symm⟩
  let G := relativeGroupLaw (P := algEquivZeroGroupCut c ε) hD
  let m := G.mul t i j
  let b : SchemeHomOver s t := ⟨pullback.lift x.val y.val (x.property.trans y.property.symm),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.toBase)
      (pullback.lift_fst _ _ _)).trans x.property)⟩
  have hx : postComp i b = x := Subtype.ext (pullback.lift_fst _ _ _)
  have hy : postComp j b = y := Subtype.ext (pullback.lift_snd _ _ _)
  have : IsFinite (curveChange π₂.val π₂.property D.toBase) :=
    isFinite_mapT c c' D.toBase π₂.val π₂.property
  have : Surjective (curveChange π₂.val π₂.property D.toBase) :=
    stable c c' D.toBase π₂.val π₂.property @Surjective inferInstance
  have : IsFinite (curveChange π₂.val π₂.property t) := isFinite_mapT c c' t π₂.val π₂.property
  have : Surjective (curveChange π₂.val π₂.property t) :=
    stable c c' t π₂.val π₂.property @Surjective inferInstance
  let p := curveChange π₂.val π₂.property t
  let q := curveChange π₁.val π₁.property t
  obtain ⟨_, _, _, _, special, _⟩ := hNm (curveChange π₂.val π₂.property D.toBase) hnorm
  obtain ⟨_, respect, mult, _⟩ := hNm p hnorm₂
  let L := (Scheme.Modules.pullback (curveChange π₁.val π₁.property D.toBase)).obj hD.poincare.L
  let Q (g : SchemeHomOver t D.toBase) :=
    (Scheme.Modules.pullback q).obj (hD.poincare.pullbackAlong g).L
  have line (g : SchemeHomOver t D.toBase) : Scheme.Modules.IsInvertible (Q g) :=
    (hD.poincare.pullbackAlong g).isInvertible.pullback q
  have atPoint (g : SchemeHomOver t D.toBase) (fl : Flat g.val) :
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c g)).obj
        (Nm (curveChange π₂.val π₂.property D.toBase) L) ≅ Nm p (Q g)) := by
    have : Flat (baseChangeSnd c g) :=
      MorphismProperty.of_isPullback (P := @Flat) (RelPicard.isPullback_baseChangeSnd c g).flip fl
    have inv : Scheme.Modules.IsInvertible L := hD.poincare.isInvertible.pullback _
    obtain ⟨base⟩ := special (baseChangeSnd c g) p (baseChangeSnd c' g)
      (isPullback_baseChangeSnd_curveChange π₂.val π₂.property g) hnorm₂ L inv
    exact ⟨base ≪≫ (respect _ (Q g) (inv.pullback (baseChangeSnd c' g))
      ⟨Stacks.Cech.pullbackSquareIso _ _ _ _
        (curveChange_baseChangeSnd π₁.val π₁.property g).symm hD.poincare.L⟩).some⟩
  have prod := hD.nonempty_pullbackAlong_mul_iso (P := algEquivZeroGroupCut c ε) t i j
  have law := respect (Q m) (Q i ⊗ Q j) (line m)
    ⟨(Scheme.Modules.pullback q).mapIso prod.some ≪≫ Scheme.Modules.pullbackTensorObjIso q _ _⟩
  have im := atPoint m (flat_mul_fst_snd (P := algEquivZeroGroupCut c ε) hD)
  have ii := atPoint i (inferInstanceAs (Flat (pullback.fst D.toBase D.toBase)))
  have ij := atPoint j (inferInstanceAs (Flat (pullback.snd D.toBase D.toBase)))
  have univ := normalizeProduct (ε := ε) hinv m i j
    (im.some ≪≫ law.some ≪≫ (mult _ _ (line i) (line j)).some ≪≫ (ii.some.symm ⊗ᵢ ij.some.symm))
  have result := productAt G (RigidifiedLineBundle.ofInvertible (ε := ε) _ hinv) i j b univ
  rw [hx, hy] at result
  exact result

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
