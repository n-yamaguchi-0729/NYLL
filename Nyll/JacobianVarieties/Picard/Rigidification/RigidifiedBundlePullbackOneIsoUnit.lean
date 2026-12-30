/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Category
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBasePullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseEquivalence
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationIsoLocIsoOnBase
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeProduct
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Pullback of the trivial rigidified bundle -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

theorem unitOfLocalComparison {S : Type} [CommRing S] {B : Scheme}
    {c : B ⟶ Spec (.of S)} (properGroup : AbelianSchemePropertyBundle S c)
    {ε : SchemeHomOver (𝟙 _) c} (N : RigidifiedLineBundle c ε (𝟙 _))
    (loc : LocIsoOnBase (pullback.snd c (𝟙 _)) N.L (𝟙_ _)) :
    Nonempty (N.L ≅ 𝟙_ _) := by
  have group : AbelianSchemePropertyBundle S (pullback.snd c (𝟙 _)) :=
    properGroup.of_isPullback (IsPullback.of_hasPullback c (𝟙 _))
  have : IsProper (pullback.snd c (𝟙 _)) := group.proper
  obtain ⟨triv⟩ := N.rigidified
  exact nonempty_iso_of_locIsoOnBase_of_pullback_iso_unit_of_forall_bijective _
    group.bijective_algebraMap_sections_pullback (rigSection c (𝟙 _) ε)
    (pullback.lift_snd _ _ _) _ _ N.isInvertible (Scheme.Modules.IsInvertible.unit _)
    loc triv (Scheme.Modules.pullbackUnitIso _)

theorem nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)
    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).val
          (by rw [Category.id_comp, (L.one _).property]))).obj M.L) (𝟙_ _)) :
    Nonempty ((M.pullbackAlong (L.one (𝟙 (Spec (CommRingCat.of S))))).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f)
        (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of S))))
        (𝟙 _)).L) := by
  let c := prodStr f f
  let e := L.one (𝟙 (Spec (.of S)))
  let a : pullback f f ⟶ pullback c f :=
    pullback.lift (𝟙 _) (L.one c).val (by rw [Category.id_comp, (L.one c).property])
  let p := pullback.fst c (𝟙 _)
  have factor : p ≫ a = baseChangeSnd c e := by
    dsimp only [p, a]
    apply pullback.hom_ext
    · rw [baseChangeSnd_over_curve, Category.assoc, pullback.lift_fst, Category.comp_id]
    · have natural : c ≫ e.val = (L.one c).val :=
        congrArg Subtype.val (L.one_natural (𝟙 _) c c (Category.comp_id _))
      rw [baseChangeSnd_over_test, Category.assoc, pullback.lift_snd, ← natural,
        ← Category.assoc, pullback.condition, Category.assoc, Category.id_comp]
  apply unitOfLocalComparison (hA.prodStr_commRing hA) (M.pullbackAlong e)
  let iso := (Scheme.Modules.pullbackComp p a).app M.L ≪≫
    (Scheme.Modules.pullbackCongr factor).app M.L
  intro x
  obtain ⟨U, hx, ⟨localIso⟩⟩ :=
    LocIsoOnBase.pullback_of_comp_eq (g := c) (pullback.snd c (𝟙 _)) p (𝟙 _)
      pullback.condition h₃ x
  let restrict := Scheme.Modules.pullback ((pullback.snd c (𝟙 _)) ⁻¹ᵁ U).ι
  exact ⟨U, hx, ⟨restrict.mapIso iso.symm ≪≫ localIso ≪≫
    restrict.mapIso (Scheme.Modules.pullbackUnitIso p)⟩⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
