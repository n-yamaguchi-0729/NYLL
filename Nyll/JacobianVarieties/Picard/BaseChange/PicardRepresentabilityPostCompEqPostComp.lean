/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.InversePairSections
public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityHomClassifiesRigidifyPullbackCurveChange
public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityPullbackHomInvCompPullbackHomHom

/-! # Commuting curve actions on normalized Poincaré families -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.ChangeRigidification

noncomputable section

namespace JacobianVarieties.Picard.Proofs.PostCompositionTransport.RTNAux

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}

/-- The bundle is algebraically equivalent to zero on every geometric fibre. -/
def CutL (c : C ⟶ Spec (CommRingCat.of R)) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (L : (pullback c t).Modules) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T),
    IsAlgEquivZero (fibreAt c t s) ((Scheme.Modules.pullback (pullback.fst
      (pullback.snd c t) s)).obj L)

theorem cutL_of_mem {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)}
    (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M) : CutL c t M.L := hM

theorem cutL_curveChange (f : C' ⟶ C) (hf : f ≫ c = c') {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R))
    {L : (pullback c t).Modules} (hL : CutL c t L) :
    CutL c' t ((Scheme.Modules.pullback (curveChange f hf t)).obj L) := by
  intro k _ _ s
  have over := curveChange_snd f hf t
  have line := (hL k s).pullback _ (NormChange.mapT_snd _ _ s _ over)
  exact line.of_iso (Stacks.Cech.pullbackSquareIso _ _ _ _
    (NormChange.cartesian _ _ s _ over).w.symm L)

theorem ofInvertible_cut {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'} {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) {L : (pullback c' t).Modules} (hL :
      Scheme.Modules.IsInvertible L)
    (hcut : CutL c' t L) : FibrewiseAlgEquivZero (RigidifiedLineBundle.ofInvertible (ε := ε') L hL)
      := by
  intro k _ _ s
  obtain ⟨i⟩ := NormChange.nonempty_pullback_fst_ofInvertible_iso (ε := ε') L hL s
  exact (hcut k s).of_iso i.symm

end JacobianVarieties.Picard.Proofs.PostCompositionTransport.RTNAux

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-- A second normalization removes the first correction, a line from the test scheme. -/
theorem repointComp {R : Type u} [CommRing R] {C B A T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {b : B ⟶ Spec (.of R)} {a : A ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} (δ : SchemeHomOver (𝟙 _) b) (η : SchemeHomOver (𝟙 _) a)
    {s t : T ⟶ Spec (.of R)} (M : RigidifiedLineBundle c ε s)
    (p : pullback b t ⟶ pullback c s) (q : pullback a t ⟶ pullback b t)
    (r : pullback a t ⟶ pullback c s) (w : q ≫ p = r)
    (over : q ≫ pullback.snd b t = pullback.snd a t) :
    Nonempty ((repoint η q (repoint δ p M)).L ≅ (repoint η r M).L) := by
  let L := (Scheme.Modules.pullback p).obj M.L
  let Q := rigCorrection δ t L
  have inv : Scheme.Modules.IsInvertible Q :=
    ((M.isInvertible.pullback p).pullback (rigSection b t δ)).dual.1
  refine normalizeBase η (M.isInvertible.pullback r) inv
    (Scheme.Modules.pullbackTensorObjIso q L ((Scheme.Modules.pullback (pullback.snd b t)).obj Q)
      ≪≫ (?_ ⊗ᵢ ?_))
  · exact (Scheme.Modules.pullbackComp q p).app M.L ≪≫ (Scheme.Modules.pullbackCongr w).app M.L
  · exact (Scheme.Modules.pullbackComp q _).app Q ≪≫ (Scheme.Modules.pullbackCongr over).app Q

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open RigidifiedLineBundle

/-- The transport rule specializes to the dual correction at each classified point. -/
theorem transportAtPoint {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (p : C ⟶ C) (w : p ≫ c = c) (θ : SchemeHomOver D.toBase D.toBase)
    (law : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
      (M : RigidifiedLineBundle c ε t) (m : FibrewiseAlgEquivZero M)
      (N : RigidifiedLineBundle c ε t) (n : FibrewiseAlgEquivZero N)
      (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ (Scheme.Modules.pullback (curveChange p w t)).obj M.L ⊗
          (Scheme.Modules.pullback (pullback.snd c t)).obj Q) →
        postComp θ (h.classify t M m) = h.classify t N n)
    {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t D.toBase) :
    Nonempty ((h.poincare.pullbackAlong (postComp θ x)).L ≅
      (repoint ε (curveChange p w t) (h.poincare.pullbackAlong x)).L) := by
  refine h.transformPoint h (fun s => repoint ε (curveChange p w s))
    (fun s _ m => repointCut ε _ (curveChange_snd p w s) m) θ ?_ x _
    ((algEquivZeroCut c ε).pullback_mem _ _ x _ h.poincare_mem) ⟨Iso.refl _⟩
  intro U s M m
  exact law s M m _ (repointCut ε _ (curveChange_snd p w s) m)
    (rigCorrection ε s ((Scheme.Modules.pullback (curveChange p w s)).obj M.L))
    ((M.isInvertible.pullback _).pullback (rigSection c s ε)).dual.1 ⟨Iso.refl _⟩

open JacobianVarieties.Picard.Proofs.PullbackInverse.Sub2 in
theorem postComp_eq_postComp_of_rigidify_pullback_curveChange_of_transport_of_hom_comp_eq
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) c'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (h' : RepresentsRelSubPic c' ε'
      (algEquivZeroCut c' ε') D')
    (f : C' ⟶ C) (hf : f ≫ c = c')
    (ν : SchemeHomOver D.toBase D'.toBase)
    (hν : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
        Nonempty ((h'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a ν)).L ≅
          Scheme.Modules.rigidify (rigSection c' t ε') (pullback.snd c' t)
            ((Scheme.Modules.pullback (curveChange f hf t)).obj (h.poincare.pullbackAlong a).L)))
    (W : C ≅ C) (hW' : W.inv ≫ c = c)
    (α : C' ≅ C') (_hα : α.hom ≫ c' = c') (hα' : α.inv ≫ c' = c')
    (hcomm : α.hom ≫ f = f ≫ W.hom)
    (θW : SchemeHomOver D.toBase D.toBase)
    (hθW : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle c ε t) (hN : FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ (Scheme.Modules.pullback (curveChange (c := c) (c' := c) W.inv hW' t)).obj
          M.L ⊗
          (Scheme.Modules.pullback (pullback.snd c t)).obj Q) →
        postComp θW (h.classify t M hM) = h.classify t N hN))
    (θα : SchemeHomOver D'.toBase D'.toBase)
    (hθα : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c' ε' t) (hM : FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle c' ε' t) (hN : FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ (Scheme.Modules.pullback (curveChange (c := c') (c' := c') α.inv hα'
          t)).obj M.L ⊗
          (Scheme.Modules.pullback (pullback.snd c' t)).obj Q) →
        postComp θα (h'.classify t M hM) = h'.classify t N hN)) :
    postComp ν θW = postComp θα ν := by
  have comm : α.inv ≫ f = f ≫ W.inv := by
    apply (cancel_epi α.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, hcomm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  let x := schemeHomOverId D.toBase
  let M := h.poincare.pullbackAlong x
  let q := curveChange f hf D.toBase
  let p := curveChange W.inv hW' D.toBase
  let r := curveChange α.inv hα' D.toBase
  have sq : q ≫ p = r ≫ q := by
    have over : (f ≫ W.inv) ≫ c = c' := by rw [Category.assoc, hW', hf]
    exact (curveChange_comp W.inv hW' f hf _ over rfl D.toBase).trans
      (curveChange_comp f hf α.inv hα' _ over comm D.toBase).symm
  have source : Nonempty ((h.poincare.pullbackAlong θW).L ≅ (repoint ε p M).L) := by
    have e := h.transportAtPoint W.inv hW' θW hθW x
    rw [show postComp θW x = θW from schemeHomOverComp_id_left θW] at e
    exact e
  have target : Nonempty ((h'.poincare.pullbackAlong ν).L ≅ (repoint ε' q M).L) := by
    have e := hν D.toBase (schemeHomOverId D.toBase)
    rw [NeronModelInfra.schemeHomOverComp_id_left] at e
    exact e
  obtain ⟨left⟩ := repointComp ε ε' M p q (q ≫ p) rfl (curveChange_snd f hf D.toBase)
  obtain ⟨right⟩ := repointComp ε' ε' M q r (q ≫ p) sq.symm (curveChange_snd α.inv hα' D.toBase)
  apply h'.ext_of_iso D.toBase
  exact ⟨(hν D.toBase θW).some ≪≫
    repointIso ε' q (M := h.poincare.pullbackAlong θW) (N := repoint ε p M) source.some ≪≫
    left ≪≫ right.symm ≪≫
    (repointIso ε' r (M := h'.poincare.pullbackAlong ν) (N := repoint ε' q M) target.some).symm ≪≫
    (h'.transportAtPoint α.inv hα' θα hθα ν).some.symm⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
