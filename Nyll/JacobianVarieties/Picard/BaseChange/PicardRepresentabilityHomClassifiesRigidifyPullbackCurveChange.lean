/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.JacobianVarieties.Picard.Representability.UniqueHom
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityCompMulEqMulCompTransform
public import Nyll.SchemeTheory.Modules.Invertible.Field

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange

/-! # Rigidified inverse image along maps of test families -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

noncomputable section

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

variable {R : Type u} [CommRing R] {C C' T : Scheme.{u}}
  {c : C ⟶ Spec (.of R)} {c' : C' ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} (ε' : SchemeHomOver (𝟙 _) c')
  {t v : T ⟶ Spec (.of R)} (p : pullback c' v ⟶ pullback c t)

/-- The two structure maps of the test scheme may differ. -/
def repoint (M : RigidifiedLineBundle c ε t) : RigidifiedLineBundle c' ε' v :=
  ofInvertible _ (M.isInvertible.pullback p)

/-- The isomorphism induced by pullback and rigidification at the new section. -/
def repointIso {M N : RigidifiedLineBundle c ε t} (e : M.L ≅ N.L) :
    (repoint ε' p M).L ≅ (repoint ε' p N).L :=
  Scheme.Modules.rigidifyMapIso (rigSection c' v ε') (pullback.snd c' v)
    ((Scheme.Modules.pullback p).mapIso e)

theorem repointCut (w : p ≫ pullback.snd c t = pullback.snd c' v)
    {M : RigidifiedLineBundle c ε t} (h : FibrewiseAlgEquivZero M) :
    FibrewiseAlgEquivZero (repoint ε' p M) := by
  intro k _ _ s
  obtain ⟨i⟩ := NormChange.nonempty_pullback_fst_ofInvertible_iso (ε := ε') _
    (M.isInvertible.pullback p) s
  have fibre := (h k s).pullback _ (NormChange.mapT_snd _ _ s p w)
  exact fibre.of_iso (Stacks.Cech.pullbackSquareIso _ _ _ _
    (NormChange.cartesian _ _ s p w).w.symm M.L ≪≫ i.symm)

theorem repointUnit :
    Nonempty ((repoint ε' p (unit (c := c) (ε := ε) t)).L ≅ (unit (c := c') (ε := ε') v).L) :=
  (nonempty_ofInvertible_iso_of_rigidified (unit (c := c') (ε := ε') v)).map fun e =>
    Scheme.Modules.rigidifyMapIso (rigSection c' v ε') (pullback.snd c' v)
      (Scheme.Modules.pullbackUnitIso p) ≪≫ e

theorem repointTensor (M N : RigidifiedLineBundle c ε t) :
    Nonempty ((repoint ε' p (M.tensor N)).L ≅ ((repoint ε' p M).tensor (repoint ε' p N)).L) :=
  (nonempty_ofInvertible_tensor_iso (ε := ε') (M.isInvertible.pullback p)
    (N.isInvertible.pullback p)).map fun e =>
    Scheme.Modules.rigidifyMapIso (rigSection c' v ε') (pullback.snd c' v)
      (Scheme.Modules.pullbackTensorObjIso p M.L N.L) ≪≫ e

theorem repointAlong {T' : Scheme.{u}} {t' v' : T' ⟶ Spec (.of R)}
    (a : SchemeHomOver t' t) (b : SchemeHomOver v' v) (q : pullback c' v' ⟶ pullback c t')
    (comm : q ≫ baseChangeSnd c a = baseChangeSnd c' b ≫ p)
    (M : RigidifiedLineBundle c ε t) :
    Nonempty (((repoint ε' p M).pullbackAlong b).L ≅ (repoint ε' q (M.pullbackAlong a)).L) :=
  (nonempty_ofInvertible_pullbackAlong_iso (ε := ε') b (M.isInvertible.pullback p)).map
    fun e => e ≪≫ Scheme.Modules.rigidifyMapIso (rigSection c' v' ε') (pullback.snd c' v')
      (Stacks.Cech.pullbackSquareIso _ _ _ _ comm.symm M.L)

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open RigidifiedLineBundle

namespace JacobianVarieties.Picard.Proofs.PullbackCurveMap.P2mGenPull

export AlgebraicGeometry.RelPicard.NormChange (nonempty_pullback_fst_ofInvertible_iso)

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
  (f : C' ⟶ C) (hf : f ≫ c = c')

theorem hinv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (curveChange f hf t)).obj M.L) :=
  M.isInvertible.pullback (curveChange f hf t)

/-- Pull a rigidified bundle back along the change of curve and rigidify it at the new section. -/
def Phi {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    RigidifiedLineBundle c' ε' t :=
  repoint ε' (curveChange f hf t) M

theorem hcongr {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε t)
    (h : Nonempty (M.L ≅ M'.L)) :
    Nonempty ((Phi (ε' := ε') f hf t M).L ≅ (Phi (ε' := ε') f hf t M').L) :=
  h.map (repointIso ε' (curveChange f hf t) (M := M) (N := M'))

theorem hcut {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (Phi (ε' := ε') f hf t M) :=
  repointCut ε' _ (curveChange_snd f hf t) hM

theorem hunit {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Nonempty ((Phi (ε' := ε') f hf t (RigidifiedLineBundle.unit (c := c) (ε := ε) t)).L ≅
      (RigidifiedLineBundle.unit (c := c') (ε := ε') t).L) :=
  repointUnit ε' (curveChange f hf t) (ε := ε)

theorem htensor {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε t) :
    Nonempty ((Phi (ε' := ε') f hf t (M.tensor M')).L ≅
      ((Phi (ε' := ε') f hf t M).tensor (Phi (ε' := ε') f hf t M')).L) :=
  repointTensor ε' (curveChange f hf t) M M'

theorem hnat {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε t) :
    Nonempty (((Phi (ε' := ε') f hf t M).pullbackAlong ψ).L ≅
      (Phi (ε' := ε') f hf t' (M.pullbackAlong ψ)).L) :=
  repointAlong ε' _ ψ ψ _ (curveChange_baseChangeSnd f hf ψ) M

end JacobianVarieties.Picard.Proofs.PullbackCurveMap.P2mGenPull

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.PullbackCurveMap.P2mGenPull
open JacobianVarieties.Picard.Proofs.TMul.AlgebraicGeometry.RelPicard.RepresentsRelSubPic

theorem exists_hom_classifies_rigidify_pullback_curveChange
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    (f : C' ⟶ C) (hf : f ≫ c = c')
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D') :
    ∃ N : SchemeHomOver D.toBase D'.toBase,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
        Nonempty ((h'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a N)).L ≅
          Scheme.Modules.rigidify (rigSection c' t ε') (pullback.snd c' t)
            ((Scheme.Modules.pullback (curveChange f hf t)).obj (h.poincare.pullbackAlong a).L))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t D.toBase),
        NeronModelInfra.schemeHomOverComp
            ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t x y) N =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').mul t
            (NeronModelInfra.schemeHomOverComp x N) (NeronModelInfra.schemeHomOverComp y N)) ∧
      D.zeroSection ≫ N.val = D'.zeroSection := by
  obtain ⟨g, hg, _⟩ := existsUnique_hom_of_transform h' h (Phi (ε' := ε') f hf)
    (fun t => hcongr (ε' := ε') f hf t) (fun ψ => hnat (ε' := ε') f hf ψ)
    (fun t => hcut (ε' := ε') f hf t)
  refine ⟨g, ?_, comp_mul_eq_mul_comp_of_transform
    (P := algEquivZeroGroupCut c' ε') (P' := algEquivZeroGroupCut c ε)
    h' h (Phi (ε' := ε') f hf) (fun t => hcut (ε' := ε') f hf t)
    (fun t => htensor (ε' := ε') f hf t) (fun t => hunit (ε := ε) (ε' := ε') f hf t) g hg⟩
  intro T t a
  exact Quotient.exact (mk_pullbackAlong_postComp_of_transform
    (P := algEquivZeroGroupCut c' ε') (P' := algEquivZeroGroupCut c ε)
    h' h (Phi (ε' := ε') f hf) (fun t => hcut (ε' := ε') f hf t) g hg t a)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
