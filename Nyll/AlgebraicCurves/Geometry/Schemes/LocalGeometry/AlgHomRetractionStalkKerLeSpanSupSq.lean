/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
import Nyll.SchemeTheory.Divisors.SubschemeStalk
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId

/-! # The local equation of a section of a smooth relative curve

A section over a local base factors through an affine neighbourhood of
its closed point. On this separated chart the section is Cartier by
Stacks 0B9D. Transport its equation across the open immersion on stalks.
-/

public section
open CategoryTheory NeronModelInfra IsLocalRing
open SchemeTheory.LocalGeometry.SmoothnessDefect
universe u

namespace AlgebraicGeometry

private theorem principal_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (hf : Function.Bijective f) (g : B →+* C) (b : B)
    (hb : RingHom.ker g = Ideal.span {b}) :
    ∃ a, RingHom.ker (g.comp f) = Ideal.span {a} := by
  obtain ⟨a, rfl⟩ := hf.surjective b
  refine ⟨a, ?_⟩
  change (RingHom.ker g).comap f = _
  rw [hb, ← Ideal.comap_map_of_bijective f hf (I := Ideal.span {a}), Ideal.map_span,
    Set.image_singleton]

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
  (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)

include hσ in
theorem principal_stalk_kernel_of_section [SmoothOfRelativeDimension 1 c] :
    ∃ t, RingHom.ker (σ.stalkMap (closedPoint R)).hom = Ideal.span {t} := by
  obtain ⟨U, aff, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := σ (closedPoint R)) (U := ⊤) trivial
  have range : Set.range σ.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change y ∈ σ ⁻¹ᵁ U
    rw [Scheme.preimage_eq_top_of_closedPoint_mem σ hx]
    trivial
  let j := IsOpenImmersion.lift U.ι σ range
  have fac : j ≫ U.ι = σ := IsOpenImmersion.lift_fac _ _ _
  let p := U.ι ≫ c
  have hj : j ≫ p = 𝟙 _ := (Category.assoc j U.ι c).symm.trans
    ((congrArg (· ≫ c) fac).trans hσ)
  have : IsAffine U.toScheme := aff
  have : IsAffineHom p := isAffineHom_of_isAffine p
  have : SmoothOfRelativeDimension 1 p := smoothOfRelativeDimension_comp 0 1 U.ι c
  have : IsClosedImmersion (j ≫ p) := by rw [hj]; infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j p
  let y := closedPoint R
  obtain ⟨V, hy, a, _, eq⟩ := (p.isInvertible_ker_of_comp_eq_id j hj).isEffectiveCartier (j y)
  have gen : RingHom.ker (j.stalkMap y).hom =
      Ideal.span {(U.toScheme.presheaf.germ V.val (j y) hy).hom a} := by
    rw [j.ker_stalkMap_eq_stalkIdeal y, j.ker.stalkIdeal_eq_map_ideal (j y) V hy, eq,
      Ideal.map_span, Set.image_singleton]
  erw [← fac, Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
  exact principal_comp _ (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap (j y))) _ _ gen

include hσ in
theorem stalk_section_retraction :
    let := stalkAlgebra c (σ (closedPoint R))
    ∃ π : X.presheaf.stalk (σ (closedPoint R)) →ₐ[R] R,
      RingHom.ker π.toRingHom = RingHom.ker (σ.stalkMap (closedPoint R)).hom := by
  intro alg
  have key : (Scheme.ΓSpecIso (.of R)).inv ≫ c.appTop ≫
      X.presheaf.germ ⊤ (σ (closedPoint R)) trivial ≫ Scheme.stalkClosedPointTo σ = 𝟙 _ := by
    have top : X.presheaf.germ ⊤ (σ (closedPoint R)) trivial ≫ Scheme.stalkClosedPointTo σ =
        σ.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := Scheme.germ_stalkClosedPointTo σ ⊤ trivial
    rw [top, ← Category.assoc c.appTop, ← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  refine ⟨{ (Scheme.stalkClosedPointTo σ).hom with
    commutes' := fun a => by
      have h := congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R => f.hom a) key
      exact h }, ?_⟩
  ext z
  exact (map_eq_zero_iff (stalkClosedPointIso (.of R)).hom.hom
    (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of R)).hom).injective :
    (stalkClosedPointIso (.of R)).hom.hom ((σ.stalkMap (closedPoint R)).hom z) = 0 ↔ _)

omit [IsLocalRing R] in
theorem finite_stalk_differentials [LocallyOfFiniteType c] (x : X) :
    let := stalkAlgebra c x
    Module.Finite (X.presheaf.stalk x) Ω[(X.presheaf.stalk x)⁄R] := by
  intro alg
  obtain ⟨U, aff, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := x) (U := ⊤) trivial
  let y : U := ⟨x, hx⟩
  let := c.sectionsAlgebra U
  let := X.presheaf.algebra_section_stalk y
  have : Algebra.FiniteType R Γ(X, U) := finiteType_sectionsAlgebra c U aff
  have : IsScalarTower R Γ(X, U) (X.presheaf.stalk x) := sectionsAlgebra_isScalarTower c U x hx
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (aff.primeIdealOf y).asIdeal :=
    aff.isLocalization_stalk y
  have : Algebra.EssFiniteType Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.of_isLocalization _ (aff.primeIdealOf y).asIdeal.primeCompl
  have : Algebra.EssFiniteType R (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.comp R Γ(X, U) (X.presheaf.stalk x)
  infer_instance

theorem
 exists_algHom_retraction_stalk_and_ker_le_span_sup_sq_of_section_of_smoothOfRelativeDimension_one
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R))
    [SmoothOfRelativeDimension 1 c]
    (σ : Spec (CommRingCat.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (s : Spec (CommRingCat.of R)) (hs : IsClosed ({s} : Set (Spec (CommRingCat.of R)))) :
    let : Algebra R (X.presheaf.stalk (σ.base s)) := ((X.presheaf.germ ⊤ (σ.base s)
      trivial).hom.comp
        (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    ∃ (π : X.presheaf.stalk (σ.base s) →ₐ[R] R) (t : X.presheaf.stalk (σ.base s)),
      RingHom.ker (Scheme.Hom.stalkMap σ s).hom ≤ RingHom.ker π.toRingHom ∧
      π t = 0 ∧ (RingHom.ker π.toRingHom ≤ Ideal.span {t} ⊔ RingHom.ker π.toRingHom ^ 2) ∧
      Module.Finite (X.presheaf.stalk (σ.base s)) Ω[(X.presheaf.stalk (σ.base s))⁄R] := by
  have e : s = closedPoint R :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mp hs))
  subst s
  intro alg
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨π, ker⟩ := stalk_section_retraction c σ hσ
  obtain ⟨t, eq⟩ := principal_stalk_kernel_of_section c σ hσ
  have span : RingHom.ker π.toRingHom = Ideal.span {t} := ker.trans eq
  exact ⟨π, t, ker.ge, RingHom.mem_ker.mp (span.symm ▸ Ideal.subset_span (Set.mem_singleton t)),
    span.le.trans le_sup_left, finite_stalk_differentials c _⟩

end AlgebraicGeometry
