/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalEmpty
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsRepresentableSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor

/-! # Affine neighbourhoods in the divisor scheme -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

section Locus

variable {𝒞 S Y : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {y : Y ⟶ S}
    {Duniv : RelEffCartierDiv f r y}

/-- The preimage of the supported subfunctor in the representing scheme. -/
noncomputable def locusPoint (hU : Duniv.IsUniversal) (U : 𝒞.Opens) (T : Scheme.{u})
    (a : T ⟶ (Duniv.supportedInLocus U).toScheme) :
    (supportedIn f r U).toFunctor.obj (op T) := by
  let W := Duniv.supportedInLocus U
  refine ⟨hU.homEquiv T (a ≫ W.ι), ?_⟩
  exact (Duniv.supportedIn_pullbackAlong_iff U (a ≫ W.ι) rfl).mpr
    (by rintro _ ⟨z, rfl⟩; exact (a z).property)

theorem locusPoint_bijective (hU : Duniv.IsUniversal) (U : 𝒞.Opens) (T : Scheme.{u}) :
    Function.Bijective (locusPoint hU U T) := by
  let W := Duniv.supportedInLocus U
  constructor
  · intro a b eq
    exact (cancel_mono W.ι).mp ((hU.homEquiv T).injective (congrArg Subtype.val eq))
  · intro x
    obtain ⟨φ, hφ⟩ := (hU.homEquiv T).surjective x.val
    have mem : hU.homEquiv T φ ∈ (supportedIn f r U).obj (op T) := by
      rw [hφ]
      exact x.property
    have h : (Duniv.pullbackAlong φ rfl).SupportedIn U := mem
    have inside : Set.range φ ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact (Duniv.supportedIn_pullbackAlong_iff U φ rfl).mp h
    exact ⟨IsOpenImmersion.lift W.ι φ inside, Subtype.ext
      ((congrArg (hU.homEquiv T) (IsOpenImmersion.lift_fac W.ι φ inside)).trans hφ)⟩

/-- The support condition on the universal family represents support on every test family. -/
noncomputable def IsUniversal.locusRepresentation (hU : Duniv.IsUniversal) (U : 𝒞.Opens) :
    (supportedIn f r U).toFunctor.RepresentableBy (Duniv.supportedInLocus U).toScheme where
  homEquiv {T} := Equiv.ofBijective _ (locusPoint_bijective hU U T)
  homEquiv_comp {T _T'} φ ψ := Subtype.ext
    ((congrArg (hU.homEquiv T) (Category.assoc φ ψ (Duniv.supportedInLocus U).ι)).trans
      (hU.representableBy.homEquiv_comp φ (ψ ≫ (Duniv.supportedInLocus U).ι)))

private theorem iso_of_universal_zero {D : RelEffCartierDiv f 0 y} (h : D.IsUniversal) :
    IsIso y := by
  let e := h.representableBy.uniqueUpToIso (isUniversal_empty f).representableBy
  have eq : e.hom ≫ 𝟙 S = 𝟙 Y ≫ y :=
    congrArg Sigma.fst (((isUniversal_empty f).homEquiv Y).apply_symm_apply (h.homEquiv Y (𝟙 Y)))
  rw [Category.comp_id, Category.id_comp] at eq
  rw [← eq]
  infer_instance

end Locus

theorem IsUniversal.exists_isAffineOpen_of_finset
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (hcov : ∀ (V : S.affineOpens) (F : Finset 𝒞), (∀ x ∈ F, f x ∈ (V : S.Opens)) →
      ∃ U : 𝒞.Opens, IsAffineOpen U ∧ U ≤ f ⁻¹ᵁ (V : S.Opens) ∧ ∀ x ∈ F, x ∈ U)
    {r : ℕ} {Y : Scheme.{u}} {y : Y ⟶ S} {Duniv : RelEffCartierDiv f r y}
    (hU : Duniv.IsUniversal) (V : S.affineOpens) (F : Finset Y)
    (hF : ∀ p ∈ F, y p ∈ (V : S.Opens)) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ W ≤ y ⁻¹ᵁ (V : S.Opens) ∧ ∀ p ∈ F, p ∈ W := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := iso_of_universal_zero hU
    exact ⟨_, V.property.preimage_of_isIso y, le_rfl, hF⟩
  let fibre (p : Y) := ((Duniv.finite_fibreSupport p).image (pullback.fst f y)).toFinset
  have overBase : ∀ c ∈ F.biUnion fibre, f c ∈ V.val := by
    intro c hc
    obtain ⟨p, hp, hcp⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨z, hz, rfl⟩ := (Set.Finite.mem_toFinset _).mp hcp
    have above : pullback.snd f y z = p := hz.2
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, above]
    exact hF p hp
  obtain ⟨U, affine, sub, contains⟩ := hcov V (F.biUnion fibre) overBase
  let W := Duniv.supportedInLocus U
  obtain ⟨X, aff, ⟨rep⟩⟩ := isRepresentable_supportedIn f r V ⟨U, affine⟩ sub
  have := aff hr
  have openAffine : IsAffineOpen W :=
    IsAffine.of_isIso (rep.uniqueUpToIso (hU.locusRepresentation U)).inv
  have inside := (Duniv.supportedIn_pullbackAlong_iff U W.ι rfl).mpr (Scheme.Opens.range_ι W).le
  have range := range_subset_of_supportedIn f r V U sub (Duniv.pullbackAlong W.ι rfl) inside hr
  rw [Scheme.Opens.range_ι] at range
  refine ⟨W, openAffine, fun p hp => range ⟨⟨p, hp⟩, rfl⟩, ?_⟩
  intro p hp
  apply (Duniv.mem_supportedInLocus_iff_fibre U p).mpr
  intro c hc
  exact contains c (Finset.mem_biUnion.mpr ⟨p, hp, (Set.Finite.mem_toFinset _).mpr hc⟩)

end AlgebraicGeometry.RelEffCartierDiv
