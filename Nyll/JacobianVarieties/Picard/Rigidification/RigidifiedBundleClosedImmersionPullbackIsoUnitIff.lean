/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Noetherian.Defs
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleClosedImmersionIff
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Translation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleClosedImmersionIffLocallyIsoOver
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleIsoUnitIffOpenCover

/-! # Closed immersion criterion for a rigidified pullback to be trivial -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityIdeal.P2mSeesawAffineRep

/-- For a rigidified line, local triviality above the test scheme is enough.
The square criterion avoids choosing an isomorphism between iterated fibre products. -/
theorem trivial_iff_local {R : Type} [CommRing R] {A X T : Scheme.{0}} {f : A ⟶ Spec (.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {g : X ⟶ Spec (.of R)} (M : RigidifiedLineBundle f (L.one (𝟙 _)) g)
    {t : T ⟶ Spec (.of R)} (ψ : SchemeHomOver t g) :
    Nonempty ((M.pullbackAlong ψ).L ≅ (unit (c := f) (ε := L.one (𝟙 _)) t).L) ↔
      F (pullback.snd f g) M.L ψ.val := by
  rw [squares]
  constructor
  · rintro ⟨i⟩ x
    refine ⟨⊤, trivial, fun Y a b w _ => ?_⟩
    let d := pullback.lift (a ≫ pullback.fst f g) b (show (a ≫ pullback.fst f g) ≫ f = b ≫ t by
      rw [Category.assoc, pullback.condition, ← Category.assoc, w, Category.assoc, ψ.property])
    have fac : d ≫ baseChangeSnd f ψ = a := by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeSnd_over_curve, pullback.lift_fst]
      · rw [Category.assoc, baseChangeSnd_over_test, pullback.lift_snd_assoc, w]
    exact ⟨Scheme.Modules.pullbackAlongFactorizationIso _ _ _ fac M.L ≪≫
      (Scheme.Modules.pullback d).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso d⟩
  · intro h
    choose U mem frame using h
    have full : TopologicalSpace.IsOpenCover U := by
      change (⨆ x, U x) = ⊤
      exact top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩
    refine (nonempty_iso_unit_iff_forall_openCover L hA g M t ψ
      (T.openCoverOfIsOpenCover U full)).mpr fun x => ?_
    let r : SchemeHomOver ((U x).ι ≫ t) t := ⟨(U x).ι, rfl⟩
    refine frame x _ (baseChangeSnd f (postComp ψ r)) (pullback.snd f _ ≫ (U x).ι) ?_
      (fun y => (pullback.snd f ((U x).ι ≫ t) y).property)
    rw [baseChangeSnd_over_test, Category.assoc]
    rfl

open Scheme.Modules.IsInvertible in
theorem exists_isClosedImmersion_forall_nonempty_pullbackAlong_iso_unit_iff_of_isNoetherianRing
    {R : Type} [CommRing R] [IsNoetherianRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType g]
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X), IsClosedImmersion ι ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver t g),
        Nonempty ((M.pullbackAlong ψ).L ≅
            (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
          ∃ ψ₀ : T ⟶ Z, ψ₀ ≫ ι = ψ.val := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have sections (B : Type) [CommRing B] [Algebra R B] :
      Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop :=
    (Function.Bijective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv)).mp
      (hA.bijective_specIso_inv_comp_appTop_of_isPullback (algebraMap R B) _ _
        (IsPullback.of_hasPullback _ _))
  obtain ⟨Z, j, cl, test⟩ :=
    exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper
      f sections g M.L (unit (c := f) (ε := L.one (𝟙 _)) g).L M.isInvertible
      (Scheme.Modules.IsInvertible.unit _)
  refine ⟨Z, j, cl, fun {T} t ψ => (trivial_iff_local L hA M ψ).trans ?_⟩
  rw [test]
  let q := pullback.snd (pullback.snd f g) ψ.val
  let i := Scheme.Modules.LocallyIsoOver.of_iso q
    (Scheme.Modules.pullbackUnitIso (pullback.fst (pullback.snd f g) ψ.val))
  exact ⟨fun h => h.trans i.symm, fun h => h.trans i⟩

theorem liftOnBase {X Y T Z : Scheme.{0}} (j : Z ⟶ X) (u : Y ⟶ X) (p : T ⟶ Y) :
    (∃ z : T ⟶ Z, z ≫ j = p ≫ u) ↔
      ∃ z : T ⟶ pullback j u, z ≫ pullback.snd j u = p := by
  constructor
  · rintro ⟨z, w⟩
    exact ⟨pullback.lift z p w, pullback.lift_snd _ _ _⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z ≫ pullback.fst j u, by rw [Category.assoc, pullback.condition, Category.assoc]⟩

theorem exists_isClosedImmersion_chart_iff_affineOpens_of_isNoetherianRing
    {R : Type} [CommRing R] [IsNoetherianRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType g]
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) (U : X.affineOpens) :
    ∃ (ZU : Scheme.{0}) (ιU : ZU ⟶ ((U : X.Opens) : Scheme.{0})), IsClosedImmersion ιU ∧
        ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψU : T ⟶ ((U : X.Opens) : Scheme.{0}))
          (hψ : (ψU ≫ (U : X.Opens).ι) ≫ g = t),
          (Nonempty ((M.pullbackAlong (⟨ψU ≫ (U : X.Opens).ι, hψ⟩ : SchemeHomOver t g)).L ≅
              (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
            ∃ ψ₀ : T ⟶ ZU, ψ₀ ≫ ιU = ψU) := by
  obtain ⟨Z, j, cl, test⟩ :=
    exists_isClosedImmersion_forall_nonempty_pullbackAlong_iso_unit_iff_of_isNoetherianRing L hA g M
  refine ⟨_, pullback.snd j U.val.ι, inferInstance, fun {T} t k w => ?_⟩
  exact (test t ⟨k ≫ U.val.ι, w⟩).trans (liftOnBase j _ k)

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
