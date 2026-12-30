/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.ClosedFiberBundleRoot
public import Nyll.JacobianVarieties.Generalized.ParameterFrameClasses
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.ChangeRigidification
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Exact comparison of a lifted tensor root with its prescribed closed fibre -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

universe u

open AlgebraicCurves.Geometry.Picard.Proofs
  RigidifiedLineBundle_exists_iso_map_pullback_rigSection_comp_eq.AlgebraicGeometry.Scheme.Modules

private theorem exists_iso_pullback_eq_of_surjective_units {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Function.Surjective (Units.map f.appTop.hom.toMonoidHom)) {A B : Y.Modules}
    (hB : Scheme.Modules.IsInvertible B) (α : A ≅ B)
    (β : (Scheme.Modules.pullback f).obj A ≅ (Scheme.Modules.pullback f).obj B) :
    ∃ α' : A ≅ B, (Scheme.Modules.pullback f).mapIso α' = β := by
  let P := Scheme.Modules.pullback f
  let δ : P.obj B ≅ P.obj B := (P.mapIso α).symm ≪≫ β
  obtain ⟨u, hu⟩ := GeneralizedJacobian.Scalars.exists_scalarAut (hB.pullback f) δ
  obtain ⟨v, hv⟩ := hf u
  let γ := smulIso v B
  have hγ : P.mapIso γ = δ :=
    (pullback_mapIso_smulIso f v B).trans ((congrArg (fun w ↦ smulIso w (P.obj B)) hv).trans hu)
  refine ⟨α ≪≫ γ, ?_⟩
  calc
    P.mapIso (α ≪≫ γ) = P.mapIso α ≪≫ P.mapIso γ := P.mapIso_trans α γ
    _ = P.mapIso α ≪≫ δ := congrArg (fun e ↦ P.mapIso α ≪≫ e) hγ
    _ = β := by
      apply Iso.ext
      exact (P.mapIso α).hom_inv_id_assoc β.hom

private theorem surjective_spec_residue_units (R : Type u) [CommRing R] [IsLocalRing R] :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    Function.Surjective (Units.map s.appTop.hom.toMonoidHom) := by
  intro s u
  let k := IsLocalRing.ResidueField R
  let eR : R ≃+* Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let ek : k ≃+* Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  obtain ⟨u₀, rfl⟩ := (Units.mapEquiv ek.toMulEquiv).surjective u
  have hres : Function.Surjective (IsLocalRing.residue R) := IsLocalRing.residue_surjective
  obtain ⟨v, hv⟩ := IsLocalRing.surjective_units_map_of_local_ringHom (IsLocalRing.residue R)
    hres (IsLocalHom.of_surjective _ hres) u₀
  refine ⟨Units.mapEquiv eR.toMulEquiv v, ?_⟩
  apply Units.ext
  have hv' : IsLocalRing.residue R (v : R) = (u₀ : k) := congrArg (fun w : kˣ ↦ (w : k)) hv
  have hNat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (IsLocalRing.residue R))) (v : R)
  change ek (IsLocalRing.residue R (v : R)) = s.appTop (eR (v : R)) at hNat
  change s.appTop (eR (v : R)) = ek (u₀ : k)
  exact hNat.symm.trans (congrArg ek hv')

private theorem surjective_closedFiber_globalUnits {R : Type u} [CommRing R] [IsLocalRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c] [Smooth c] [GeometricallyIntegral c] :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    Function.Surjective (Units.map (baseChangeSnd c ρ).appTop.hom.toMonoidHom) := by
  intro s ρ u
  let p := pullback.snd c s
  let pR := pullback.snd c (𝟙 (Spec (.of R)))
  let r := baseChangeSnd c ρ
  let : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let : IsProper p := inferInstanceAs (IsProper (pullback.snd c s))
  let : Smooth p := inferInstanceAs (Smooth (pullback.snd c s))
  let : GeometricallyConnected p := inferInstanceAs (GeometricallyConnected (pullback.snd c s))
  let e := GeneralizedJacobian.RigidifiedLineBundle.parameterUnitsEquiv p
  obtain ⟨a, ha⟩ := e.surjective u
  have ha' : Units.map p.appTop.hom.toMonoidHom a = u :=
    (GeneralizedJacobian.RigidifiedLineBundle.parameterUnitsEquiv_apply p a).symm.trans ha
  obtain ⟨b, hb⟩ := surjective_spec_residue_units R a
  have hbase : r ≫ pR = p ≫ s := ChangeRigidification.baseChangeSnd_snd (c := c) ρ
  refine ⟨Units.map pR.appTop.hom.toMonoidHom b, ?_⟩
  change Units.map r.appTop.hom.toMonoidHom (Units.map pR.appTop.hom.toMonoidHom b) = u
  calc
    Units.map r.appTop.hom.toMonoidHom (Units.map pR.appTop.hom.toMonoidHom b) =
        Units.map (r ≫ pR).appTop.hom.toMonoidHom b :=
      (GeneralizedJacobian.RigidifiedLineBundle.unitRestriction_comp pR r b).symm
    _ = Units.map (p ≫ s).appTop.hom.toMonoidHom b :=
      congrArg (fun f ↦ Units.map f.appTop.hom.toMonoidHom b) hbase
    _ = Units.map p.appTop.hom.toMonoidHom (Units.map s.appTop.hom.toMonoidHom b) :=
      GeneralizedJacobian.RigidifiedLineBundle.unitRestriction_comp s p b
    _ = Units.map p.appTop.hom.toMonoidHom a := congrArg (Units.map p.appTop.hom.toMonoidHom) hb
    _ = u := ha'

/-- The tensor power of the lifted root has exactly the prescribed comparison
on the closed fibre, using the actual pullback and tensor-power isomorphisms. -/
theorem exists_tensorRoot_of_closedFiber_pointDivisor_compatible
    {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    (n : ℕ) (hn : IsUnit (n : R))
    (M : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    ∀ (N : RigidifiedLineBundle c ε s) (d : List (Bool × SchemeHomOver s c)),
      Nonempty (N.L ≅ signedPointDivisorBundle c d) →
      ∀ (β : N.L.tensorPow n ≅ (M.pullbackAlong ρ).L),
        ∃ (L : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) (α : L.L.tensorPow n ≅ M.L)
          (e : (L.pullbackAlong ρ).L ≅ N.L),
          (Scheme.Modules.pullback (baseChangeSnd c ρ)).mapIso α =
            Scheme.Modules.pullbackTensorPowIso (baseChangeSnd c ρ) L.L n ≪≫
              Scheme.Modules.tensorPowMapIso e n ≪≫ β := by
  intro s ρ N d hD β
  obtain ⟨L, ⟨α⟩, ⟨e⟩⟩ :=
    h.exists_tensorRoot_of_closedFiber_pointDivisor n hn M N d hD ⟨β⟩
  let r := baseChangeSnd c ρ
  let target := Scheme.Modules.pullbackTensorPowIso r L.L n ≪≫
    Scheme.Modules.tensorPowMapIso e n ≪≫ β
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hr := surjective_closedFiber_globalUnits c
  obtain ⟨α', hα'⟩ := exists_iso_pullback_eq_of_surjective_units r hr M.isInvertible α target
  exact ⟨L, α', e, hα'⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
