/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.LocallyQuasiFiniteFlat
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafDataComapKerSubschemeIotaCompMapOnProdOverEqSaturated
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafDataFlatSubschemeInclusionComp

/-! # Recovering the degree of a flat closure from its generic fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

namespace AlgebraicGeometry.RelEffCartierDiv

universe u

/-- A proper flat family over a Noetherian domain of dimension at most one
has constant finite rank if a Cartesian model of its generic fibre does. -/
theorem rankOfGenericSquare {R K : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.DimensionLEOne R] [Field K] [Algebra R K]
    [IsFractionRing R K] {X Y : Scheme.{u}} {i : Y ⟶ X}
    {p : X ⟶ Spec (.of R)} [IsProper p] [Flat p] {q : Y ⟶ Spec (.of K)}
    (sq : IsPullback i q p (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {n : ℕ} (deg : IsFiniteLocallyFreeOfRank q n) :
    IsFiniteLocallyFreeOfRank p n := by
  have free : IsFiniteLocallyFree q := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q n
  obtain ⟨fin, flat, pres⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation q).mp free
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : LocallyQuasiFinite (pullback.snd p j) := by
    dsimp only [j]
    rw [← sq.isoPullback_inv_snd]
    infer_instance
  have : LocallyQuasiFinite p :=
    LocallyQuasiFinite.of_flat_of_locallyQuasiFinite_genericFiber (K := K) p
  have : IsFinite p := IsFinite.of_isProper_of_locallyQuasiFinite p
  have : LocallyOfFinitePresentation p := inferInstance
  have : PreconnectedSpace (Spec (.of R)) :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  obtain ⟨η⟩ : Nonempty (Spec (.of K)) := inferInstance
  apply (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq p n).mpr
  intro x
  exact (p.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace x (j η)).trans
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ sq η).symm.trans
      ((isFiniteLocallyFreeOfRank_iff_forall_finrank_eq q n).mp deg η))

/-- Test a proposed ideal without transporting the subscheme along an equality. -/
private theorem rankOfRestriction {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f]
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {g : Spec (.of O) ⟶ S} {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K]
    {t : Spec (.of K) ⟶ S} (h : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ g = t)
    {r : ℕ} (D : RelEffCartierDiv f r t) (J : (pullback f g).IdealSheafData)
    [Flat (J.subschemeι ≫ pullback.snd f g)]
    (e : J.comap (mapOnProdOver f _ h) = D.I) :
    IsFiniteLocallyFreeOfRank (J.subschemeι ≫ pullback.snd f g) r := by
  apply rankOfGenericSquare (isPullback_comap_snd_over J _ h)
  rw [e]
  exact D.finiteLocallyFreeOfRank

theorem exists_I_eq_of_flat_of_comap_mapOnProdOver_eq_of_isDiscreteValuationRing
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f]
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (g : Spec (CommRingCat.of O) ⟶ S)
    (T' : Type u) [Field T'] [Algebra O T'] [IsFractionRing O T']
    {gT : Spec (CommRingCat.of T') ⟶ S}
    (hψ : Spec.map (CommRingCat.ofHom (algebraMap O T')) ≫ g = gT)
    {r : ℕ} (E : RelEffCartierDiv f r gT)
    (J : (pullback f g).IdealSheafData) [Flat (J.subschemeι ≫ pullback.snd f g)]
    (hJ : J.comap (mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap O T'))) hψ) = E.I) :
    ∃ Ebar : RelEffCartierDiv f r g, Ebar.I = J ∧
      Ebar.pullbackAlong (Spec.map (CommRingCat.ofHom (algebraMap O T'))) hψ = E := by
  exact ⟨ofFiniteLocallyFreeOfRank f g J r (rankOfRestriction hψ E J hJ),
    rfl, RelEffCartierDiv.ext hJ⟩

open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.IdealSheafData in
theorem exists_I_eq_ker_and_pullbackAlong_eq_and_saturated_of_isDiscreteValuationRing
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f]
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (g : Spec (CommRingCat.of O) ⟶ S)
    (T' : Type u) [Field T'] [Algebra O T'] [IsFractionRing O T']
    {gT : Spec (CommRingCat.of T') ⟶ S}
    (hψ : Spec.map (CommRingCat.ofHom (algebraMap O T')) ≫ g = gT)
    {r : ℕ} (E : RelEffCartierDiv f r gT) :
    ∃ Ebar : RelEffCartierDiv f r g,
      Ebar.I = (E.I.subschemeι ≫
        mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap O T'))) hψ).ker ∧
      Ebar.pullbackAlong (Spec.map (CommRingCat.ofHom (algebraMap O T'))) hψ = E ∧
      ∀ (ϖ : O), Irreducible ϖ → ∀ (U : (pullback f g).affineOpens) (s : Γ(pullback f g, U)),
        (pullback f g).presheaf.map (homOfLE (le_top : (U : (pullback f g).Opens) ≤ ⊤)).op
            ((pullback.snd f g).appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ)) * s ∈
          Ebar.I.ideal U →
          s ∈ Ebar.I.ideal U := by
  obtain ⟨restrict, saturated⟩ :=
    comap_ker_subschemeIota_comp_mapOnProdOver_eq_and_saturated_of_isDiscreteValuationRing
      g T' hψ E.I
  have := flat_subschemeInclusion_comp_of_forall_mul_mem_of_isDiscreteValuationRing
    (pullback.snd f g) _ saturated
  exact ⟨ofFiniteLocallyFreeOfRank f g _ r (rankOfRestriction hψ E _ restrict),
    rfl, RelEffCartierDiv.ext restrict, saturated⟩

end AlgebraicGeometry.RelEffCartierDiv
