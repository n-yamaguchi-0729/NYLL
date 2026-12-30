/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Nyll.SchemeTheory.Modules.Differentials.Frames
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.Modules.Invertible.Determinant
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.BasisMapEqIsAffineOpen
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardFinite
public import StacksFrontier.AlgebraicGeometry.AffineDifferentials.SpecKaehlerEquiv
public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Local bases of differentials

The Stacks relative differential sheaf has rank equal to the smooth relative
dimension. Convert its bases to ordinary Kähler bases on affine charts, then
restrict to smaller opens or localize at a point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

universe u v

namespace SchemeTheory.NOSProofs.DifferentialBases

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- Compare the two base rings in the affine formula for relative differentials. -/
private noncomputable def affineForms {U : X.Opens} (h : IsAffineOpen U) :
    let _ := f.sectionsAlgebra U
    Γ(f.relativeDifferentials, U) ≃ₗ[Γ(X, U)] (Ω[Γ(X, U)⁄A]) := by
  intro alg
  let affine := (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
    f h (V := ⊤) le_top (isAffineOpen_top _)).choose
  have sq : (Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ U le_top =
      f.sectionsRingMap U ≫ 𝟙 Γ(X, U) := (Category.comp_id _).symm
  let comparison : (Ω[Γ(X, U)⁄A]) ≃ₗ[Γ(X, U)] Γ(f.relativeDifferentials, U) :=
    (LinearEquiv.ofBijective (CommRingCat.KaehlerDifferential.map sq).hom
      (CommRingCat.KaehlerDifferential.bijective_map sq)).trans affine.symm.toLinearEquiv
  exact comparison.symm

theorem smoothFormChart (n : ℕ) [SmoothOfRelativeDimension n f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      let _ := f.sectionsAlgebra U
      Nonempty (Module.Basis (Fin n) Γ(X, U) (Ω[Γ(X, U)⁄A])) := by
  have rank : Scheme.Modules.IsLocallyFreeOfRank n f.relativeDifferentials :=
    Scheme.Modules.IsLocallyFreeOfRank.of_stacks
      ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ n).mpr
        (isFiniteLocallyFreeOfRank_relativeDifferentials n f))
  obtain ⟨V, hx, _, bases⟩ := rank.exists_basis x
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.is_open'
  obtain ⟨b, _⟩ := bases U le
  exact ⟨U, mem, hu, ⟨b.map (affineForms f hu)⟩⟩

theorem stalk_comp_formula {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R)) (y : Y) :
    Y.fromSpecStalk y ≫ f =
      Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ Y.presheaf.germ ⊤ y trivial) := by
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc (Y.fromSpecStalk y) Y.toSpecΓ, ← Scheme.toSpecΓ_naturality]
  simp only [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end SchemeTheory.NOSProofs.DifferentialBases

open SchemeTheory.NOSProofs.DifferentialBases

namespace AlgebraicGeometry.SmoothOfRelativeDimension

theorem nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (n : ℕ) [SmoothOfRelativeDimension n f] (y : Y)
    [Algebra R (Y.presheaf.stalk y)]
    (halg : Y.fromSpecStalk y ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    Nonempty (Module.Basis (Fin n) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])) := by
  obtain ⟨U, hy, hu, ⟨b⟩⟩ := smoothFormChart f n y
  let _ := f.sectionsAlgebra U
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have compat : f.sectionsRingMap U ≫ Y.presheaf.germ U y hy =
      CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)) := by
    rw [Scheme.Hom.sectionsRingMap, Category.assoc, Scheme.Hom.appLE, Category.assoc,
      TopCat.Presheaf.germ_res]
    exact Spec.map_injective ((stalk_comp_formula f y).symm.trans halg)
  have : IsScalarTower R Γ(Y, U) (Y.presheaf.stalk y) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom compat.symm)
  have := hu.isLocalization_stalk ⟨y, hy⟩
  exact ⟨b.ofIsLocalizedModule (Y.presheaf.stalk y) (hu.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (KaehlerDifferential.map R R Γ(Y, U) (Y.presheaf.stalk y))⟩

end AlgebraicGeometry.SmoothOfRelativeDimension

theorem _root_.AlgebraicGeometry.SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    (n : ℕ) [SmoothOfRelativeDimension n p] (y : Y) :
    let : Algebra k (Y.presheaf.stalk y) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ y trivial).hom.toAlgebra
    Nonempty (Module.Basis (Fin n) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄k])) := by
  intro alg
  exact SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
    p n y (stalk_comp_formula p y)

theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le
    {B : Type u} [CommRing B] {X : Scheme.{u}} (gX : X ⟶ Spec (CommRingCat.of B))
    {W W' : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hle : W' ≤ W) {ι : Type v} :
    let := gX.sectionsAlgebra W; let := gX.sectionsAlgebra W'
    let : Algebra Γ(X, W) Γ(X, W') := (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
    ∀ [IsScalarTower B Γ(X, W) Γ(X, W')] (b : Module.Basis ι Γ(X, W) (Ω[Γ(X, W)⁄B])),
      ∃ b' : Module.Basis ι Γ(X, W') (Ω[Γ(X, W')⁄B]),
        ∀ i, b' i = KaehlerDifferential.map B B Γ(X, W) Γ(X, W') (b i) := by
  intro iW iV iWV tower b
  have etale : RingHom.Etale (X.presheaf.map (homOfLE hle).op).hom :=
    HasRingHomProperty.appLE (P := @Etale) (𝟙 X) inferInstance ⟨W, hW⟩ ⟨W', hW'⟩ hle
  have : Algebra.FormallyEtale Γ(X, W) Γ(X, W') := etale.formallyEtale
  let base := Algebra.TensorProduct.basis Γ(X, W') b
  refine ⟨base.map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B Γ(X, W) Γ(X, W')), ?_⟩
  intro i
  change KaehlerDifferential.mapBaseChange B Γ(X, W) Γ(X, W') (base i) = _
  simp only [base, Algebra.TensorProduct.basis_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul]

namespace AlgebraicGeometry.Scheme.Hom

open AbelianVarieties.NOSProofs.DifferentialFrames.WedgeFrame

theorem exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) [SmoothOfRelativeDimension d f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ e : Fin d → Γ(f.kaehler, U),
      ∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
        ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(f.kaehler, W),
          ∀ i, b i = f.kaehler.presheaf.map (homOfLE hW).op (e i) := by
  obtain ⟨U, mem, hu, ⟨b⟩⟩ := smoothFormChart f d x
  let _ := f.sectionsAlgebra U
  refine ⟨U, mem, fun i => f.kaehlerToSections U (b i), ?_⟩
  intro W le hw
  let _ := f.sectionsAlgebra W
  let _ := (X.presheaf.map (homOfLE le).op).hom.toAlgebra
  have : IsScalarTower A Γ(X, U) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => (f.sectionsRingMap_map_apply (homOfLE le).op a).symm
  obtain ⟨c, hc⟩ := f.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le hu hw le b
  let e : (Ω[Γ(X, W)⁄A]) ≃ₗ[Γ(X, W)] Γ(f.kaehler, W) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W)
      (f.kaehlerToSections_bijective_of_isAffineOpen hw)
  refine ⟨c.map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, hc]
  exact (res_toSh f le (b i)).symm

theorem isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) [SmoothOfRelativeDimension d f] :
    Scheme.Modules.IsLocallyFreeOfRank d f.kaehler ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 (f.topDifferentials d) := by
  suffices h : Scheme.Modules.IsLocallyFreeOfRank d f.kaehler from
    ⟨h, (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr
      (Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank h)⟩
  constructor
  intro x
  obtain ⟨U, hx, e, he⟩ := f.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension d x
  refine ⟨U, hx, Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis _ U e ?_⟩
  exact Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen _ e he

end AlgebraicGeometry.Scheme.Hom
