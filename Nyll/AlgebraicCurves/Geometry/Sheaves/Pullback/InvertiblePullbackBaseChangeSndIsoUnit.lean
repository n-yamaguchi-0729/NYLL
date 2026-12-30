/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.BijectiveAlgebraMapAppTop
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleBijectiveSmul
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit

import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
import Nyll.SchemeTheory.Modules.Functoriality.RelativeSpecFlatBaseChange
import Nyll.SchemeTheory.Morphisms.AppLECongr
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteTypeAlgebraOfHom

/-! # Fibrewise triviality on a reduced parameter scheme -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

open AlgebraicGeometry.RelPicard AlgebraicGeometry.Scheme.TwoAffineOpenCover

section

variable {k : Type u} [Field k] [IsAlgClosed k] {X T : Scheme.{u}}
  (c : X ⟶ Spec (.of k)) (t : T ⟶ Spec (.of k))
  {R : Type u} [CommRing R] [Algebra k R]

/-- Pasting both fibre squares gives the scalar calculation in one flat base change. -/
private theorem scalarFibre [IsProper c] [IsIntegral X] (m : PrimeSpectrum R) :
    let q := Limits.pullback.snd (Limits.pullback.snd c (specMap k R))
      (specMap R m.asIdeal.ResidueField)
    Function.Bijective (q.sectionsRingMap ⊤).hom := by
  let K := m.asIdeal.ResidueField
  have w : specMap R K ≫ specMap k R = specMap k K := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have square := fibreSquare c (specMap k R) (specMap R K) (specMap k K) w
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ c.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_algebraMap_appTop_of_isProper_of_isIntegral k c)
  have : IsIso c.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv _
  have : IsIso (fibreAt c (specMap k R) (specMap R K)).appTop :=
    (isPushout_appTop_of_flat_of_isPullback square).isIso_inr_of_isIso
  change Function.Bijective ((fibreAt c (specMap k R) (specMap R K)).sectionsRingMap ⊤).hom
  unfold Scheme.Hom.sectionsRingMap
  rw [Scheme.Hom.appLE_top_eq_appTop]
  exact ConcreteCategory.bijective_of_isIso _

/-- A closed point of the affine chart becomes a rational parameter by inverting
the scalar map on spectra. The square comparison then transports its trivialisation. -/
private theorem closedFibre [Algebra.FiniteType k R] (i : SchemeHomOver (specMap k R) t)
    (L : (Limits.pullback c t).Modules)
    (triv : ∀ z : SchemeHomOver (𝟙 _) t, Nonempty ((Scheme.Modules.pullback
      (baseChangeSnd c z)).obj L ≅ SheafOfModules.unit (Limits.pullback c (𝟙 _)).ringCatSheaf))
    (m : PrimeSpectrum R) (hm : m.asIdeal.IsMaximal) :
    let p := Limits.pullback.fst (Limits.pullback.snd c (specMap k R))
      (specMap R m.asIdeal.ResidueField)
    Nonempty ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback (baseChangeSnd c i)).obj L)
      ≅ SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c (specMap k R))
        (specMap R m.asIdeal.ResidueField)).ringCatSheaf) := by
  let K := m.asIdeal.ResidueField
  have : Algebra.FiniteType k K := Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k R K)
    (Ideal.algebraMap_residueField_surjective m.asIdeal)
  have : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
  have : Algebra.IsIntegral k K := Algebra.IsIntegral.of_finite k K
  have : IsIso (CommRingCat.ofHom (algebraMap k K)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  let b := specMap k K
  have : IsIso b := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  let a := specMap R K
  have w : a ≫ specMap k R = b := by
    dsimp only [a, b, specMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let z : SchemeHomOver (𝟙 _) t := ⟨inv b ≫ a ≫ i.val, by
    rw [Category.assoc, Category.assoc, i.property, w, IsIso.inv_hom_id]⟩
  let p := Limits.pullback.fst (Limits.pullback.snd c (specMap k R)) a
  let r := fibreAt c (specMap k R) a
  let q := Limits.pullback.lift (p ≫ Limits.pullback.fst c (specMap k R)) (r ≫ b)
    ((fibreSquare c (specMap k R) a b w).w.trans (Category.comp_id _).symm :
      (p ≫ Limits.pullback.fst c (specMap k R)) ≫ c = (r ≫ b) ≫ 𝟙 (Spec (.of k)))
  have square : q ≫ baseChangeSnd c z = p ≫ baseChangeSnd c i := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, baseChangeSnd_over_curve, Category.assoc p, baseChangeSnd_over_curve]
      dsimp only [q]
      rw [Limits.pullback.lift_fst]
    · have factor : b ≫ z.val = a ≫ i.val := IsIso.hom_inv_id_assoc b _
      rw [Category.assoc, baseChangeSnd_over_test, Category.assoc p, baseChangeSnd_over_test]
      dsimp only [q]
      rw [Limits.pullback.lift_snd_assoc, Category.assoc, factor,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ i.val) (show r ≫ a = p ≫ Limits.pullback.snd c (specMap k R) from
        Limits.pullback.condition.symm)
  exact (triv z).map fun e =>
    (Stacks.Modules.pullbackSquareIso (baseChangeSnd c z) p (baseChangeSnd c i) q square).app L ≪≫
      (Scheme.Modules.pullback q).mapIso e ≪≫ pullbackUnitIso q

end

theorem exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (L : (Limits.pullback c t).Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c τ)).obj L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf))
    (x : T) :
    ∃ U : T.Opens, x ∈ U ∧ Nonempty ((Scheme.Modules.pullback
        (baseChangeSnd c (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ t) t))).obj L ≅
      SheafOfModules.unit (Limits.pullback c (U.ι ≫ t)).ringCatSheaf) := by
  obtain ⟨V, affine, mem, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : T.Opens) from trivial)
  let R : Type u := Γ(T, V)
  let _ : Algebra k R := algebraOfHom t V
  have : Algebra.FiniteType k R := finiteType_algebraOfHom t V affine
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  let i : SchemeHomOver (specMap k R) t :=
    ⟨affine.fromSpec, (specMap_algebraMap_eq_fromSpec_comp t affine).symm⟩
  let f := Limits.pullback.snd c (specMap k R)
  let M := (Scheme.Modules.pullback (baseChangeSnd c i)).obj L
  obtain ⟨g, s, hg, frame⟩ := exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
    f (scalarFibre c) M (hL.pullback _) (closedFibre c t i L htriv) (affine.primeIdealOf ⟨x, mem⟩)
  let U := T.basicOpen (show Γ(T, V) from g)
  let D : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen g
  have image : (U : Set T) = affine.fromSpec '' (D : Set _) := by
    dsimp only [U]
    rw [← affine.fromSpec_image_basicOpen]
    rfl
  have inside : Set.range U.ι ⊆ Set.range affine.fromSpec := by
    rw [Scheme.Opens.range_ι, image]
    exact Set.image_subset_range _ _
  let a := IsOpenImmersion.lift affine.fromSpec U.ι inside
  have factor : a ≫ i.val = U.ι := IsOpenImmersion.lift_fac _ _ _
  let j : SchemeHomOver (U.ι ≫ t) (specMap k R) :=
    ⟨a, by rw [← i.property, ← Category.assoc, factor]⟩
  let W := f ⁻¹ᵁ D
  have generates : IsFrameOn s W := fun B _ sub => frame B sub
  obtain ⟨e⟩ := generates.nonempty_pullback_iso_unit W le_top le_rfl
  have lands : Set.range (baseChangeSnd c j) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change Limits.pullback.snd c (specMap k R) (baseChangeSnd c j y) ∈ D
    rw [← Scheme.Hom.comp_apply, baseChangeSnd_over_test, Scheme.Hom.comp_apply]
    let z := Limits.pullback.snd c (U.ι ≫ t) y
    have hz : U.ι z ∈ (U : Set T) := z.property
    rw [image] at hz
    obtain ⟨w, hw, eq⟩ := hz
    have h : w = a z := affine.fromSpec.isOpenEmbedding.injective
      (eq.trans (congrArg (fun l : (U : Scheme.{u}) ⟶ T => l z) factor.symm))
    change a z ∈ D
    rw [← h]
    exact hw
  let l := IsOpenImmersion.lift W.ι (baseChangeSnd c j) lands
  let u : SchemeHomOver (U.ι ≫ t) t := ⟨U.ι, rfl⟩
  have eq : baseChangeSnd c j ≫ baseChangeSnd c i = baseChangeSnd c u :=
    (baseChangeSnd_comp c i j).trans (congrArg (baseChangeSnd c)
      (show postComp i j = u from Subtype.ext factor))
  refine ⟨U, ?_, ⟨pullbackAlongFactorizationIso _ _ _ eq L ≪≫
    pullbackAlongFactorizationIso _ l W.ι (IsOpenImmersion.lift_fac _ _ _) M ≪≫
    (Scheme.Modules.pullback l).mapIso e ≪≫ pullbackUnitIso l⟩⟩
  change x ∈ (U : Set T)
  rw [image]
  exact ⟨_, hg, affine.fromSpec_primeIdealOf ⟨x, mem⟩⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
