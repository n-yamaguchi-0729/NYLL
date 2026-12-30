/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Comparison.Monodromy
public import Nyll.EtaleCohomology.KPiOne.Criterion
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.MapExact
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.ElementwiseEffaceable
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FirstCohomologyKilling.FiniteEtaleCover
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.InverseImage

/-!
# Étale cohomology as a δ-functor on finite local systems

The sheaf cohomology of a finite local system is Ext out of the constant
sheaf of integers. A class killed by a finite étale cover is effaced by
the unit of the inverse image and direct image adjunction. This is a
monomorphism into another finite local system.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isWeakSerreClass_isFiniteLocallyConstantAbelianSheaf
  isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable (X : Scheme.{u})

/-- Étale cohomology with finite locally constant coefficients as a δ-functor. -/
def etaleDelta : DeltaFunctor (Coeff X) (ModuleCat.{u + 1} ℤ) :=
  let P := isFiniteLocallyConstantAbelianSheaf.{u, u + 1, 0} X.smallEtaleTopology
  haveI := P.preservesFiniteLimits_ι_of_isWeakSerreClass
  haveI := P.preservesFiniteColimits_ι_of_isWeakSerreClass
  haveI : intCoefficients.{u + 1}.Additive := Functor.additive_of_preserves_binary_products _
  (ModuleSheafCohomology.extDeltaFunctor.{u + 1} P.ι
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).mapExact intCoefficients

/-- The underlying groups and maps are the usual `Sheaf.H` and `Sheaf.H.map`. -/
def etaleDeltaIso (q : ℕ) :
    (etaleDelta X).functor q ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat ≅
      ObjectProperty.ι _ ⋙ Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q :=
  Functor.isoWhiskerLeft
    ((isFiniteLocallyConstantAbelianSheaf.{u, u + 1, 0} X.smallEtaleTopology).ι ⋙
      Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q)
    (forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat).asEquivalence.counitIso

/-- The identification of étale cohomology in degree zero with global sections. -/
def etaleDeltaZeroIso :
    (etaleDelta X).functor 0 ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat ≅
      ObjectProperty.ι _ ⋙ sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
        (evaluation _ _).obj (op (etaleSiteTerminal X)) :=
  etaleDeltaIso X 0 ≪≫ NatIso.ofComponents
    (fun F ↦ (Sheaf.H.equiv₀ F.obj (etaleSiteTerminalIsTerminal X)).toAddCommGrpIso)
    (fun f ↦ by
      ext x
      exact (Sheaf.H.equiv₀_naturality (etaleSiteTerminalIsTerminal X) f.hom x).symm)

variable {X}

private lemma finite_inverseImage {Y : Scheme.{u}} (a : Y ⟶ X) (F : Coeff X) :
    IsFiniteLocallyConstant Y.smallEtaleTopology
      ((etaleAbelianInverseImage.{u, 0} a).obj F.obj) := by
  let f := Stacks.EtaleCohomology.smallEtaleBaseChange a
  let e := Adjunction.leftAdjointUniq
    (Functor.sheafAdjunctionContinuous f AddCommGrpCat.{u + 1}
      X.smallEtaleTopology Y.smallEtaleTopology)
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} a)
  exact isFiniteLocallyConstant_congr _ (e.app F.obj)
    (hF := isFiniteLocallyConstant_sheafPullback X.smallEtaleTopology Y.smallEtaleTopology
      f F.obj F.property)

private lemma exists_mono_killing (F : Coeff X) {q : ℕ} (c : Sheaf.H.{u + 1} F.obj q)
    (hc : KilledByFiniteEtale c) :
    ∃ (P : Coeff X) (i : F ⟶ P), Mono i ∧ Sheaf.H.map i.hom q c = 0 := by
  obtain ⟨Y, a, hf, he, hs, ha⟩ := hc
  let L := etaleAbelianInverseImage.{u, 0} a
  let R := etaleAbelianDirectImage.{u, 0} a
  let G := L.obj F.obj
  have : IsFiniteLocallyConstant Y.smallEtaleTopology G := finite_inverseImage a F
  let P : Coeff X := ⟨R.obj G, isFiniteLocallyConstant_finiteEtalePushforward_abelian.{u, 0} a G⟩
  let i : F ⟶ P :=
    ObjectProperty.homMk ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app F.obj)
  refine ⟨P, i, (ObjectProperty.ι _).mono_of_mono_map
    (mono_etaleAbelianUnit_of_surjective a F.obj), ?_⟩
  apply (etaleCohomologyDirectImageExtMap_bijective a G q).injective
  exact (etaleCohomologyDirectImageExtMap_comp_unit a F.obj q c).trans
    (ha.trans (map_zero _).symm)

private lemma effaceable_of_underlying_iso {A : Type*} [Category* A] [Abelian A]
    (H : DeltaFunctor A (ModuleCat.{u} ℤ)) (V : ℕ → (A ⥤ AddCommGrpCat.{u}))
    (e : ∀ n, H.functor n ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat ≅ V n)
    (h : ∀ (n : ℕ) (F : A) (x : (V (n + 1)).obj F),
      ∃ (P : A) (i : F ⟶ P), Mono i ∧ (V (n + 1)).map i x = 0) :
    H.ElementwiseEffaceable where
  exists_mono {F} {n} x := by
    let d := e (n + 1)
    obtain ⟨P, i, hi, hc⟩ := h n F (d.hom.app F x)
    refine ⟨P, i, hi, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (d.hom.app P)).injective
    exact (ConcreteCategory.congr_hom (d.hom.naturality i) x).trans
      (hc.trans (map_zero (d.hom.app P).hom).symm)

/-- The finite étale killing criterion implies elementwise effaceability
on the abelian category of finite local systems. -/
theorem etaleDelta_effaceable (h : X.IsEtaleKPiOne) :
    (etaleDelta X).ElementwiseEffaceable :=
  effaceable_of_underlying_iso (etaleDelta X)
    (fun q ↦ ObjectProperty.ι _ ⋙ Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q)
    (etaleDeltaIso X)
    (fun n F c ↦ exists_mono_killing F c (h.2.2.2 F.obj F.property _ n.succ_pos c))

end AlgebraicGeometry.EtaleKPiOne
