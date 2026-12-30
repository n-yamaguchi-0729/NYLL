module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular

/-!
# Regularity of pullback under local homomorphisms
-/

@[expose] public section

namespace AlgebraicCurves.Differentials.Proofs
namespace PullbackAlong_mem_regularDifferentials_of_mem_of_algEquiv

open AlgebraicCurve KaehlerDifferential
namespace RegPullIso

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- Transport of a place along the field equivalence. -/
noncomputable def pullPlace (Φ : F ≃ₐ[K] F') (w : Place K F') : Place K F :=
  (Place.congrEquiv Φ.toRingEquiv (fun a => Φ.commutes a)).symm w

theorem mem_pullPlace_iff (Φ : F ≃ₐ[K] F') (w : Place K F') (f : F) :
    f ∈ (pullPlace Φ w).toValuationSubring ↔ Φ f ∈ w.toValuationSubring :=
  Iff.rfl

theorem exists_mem_D_eq_smul_dCoord [PerfectField K] [Algebra.EssFiniteType K F'] [IsCurveOver K F']
    [∀ w : Place K F', w.DCoordGenerates] (v : Place K F') {g : F'} (hg : g ∈ v.toValuationSubring)
      :
    ∃ c ∈ v.toValuationSubring, KaehlerDifferential.D K F' g = c • v.dCoord :=
  ⟨_, v.differentialCoeff_D_mem_of_mem hg, (v.differentialCoeff_smul_dCoord _).symm⟩

/-- Locality of the field map at one pair of places suffices to transport an integral form. -/
theorem map_local_image [PerfectField K] [Algebra.EssFiniteType K F'] [IsCurveOver K F']
    [∀ w : Place K F', w.DCoordGenerates]
    (φ : F →ₐ[K] F') (v : Place K F) (w : Place K F')
    (localMap : ∀ a ∈ v.toValuationSubring, φ a ∈ w.toValuationSubring)
    {η : Ω[F⁄K]} (h : η ∈ v.regularFormImage) :
    Differential.pullbackAlong φ η ∈ w.regularFormImage := by
  obtain ⟨a, ha, rfl⟩ := (v.mem_regularFormImage η).mp h
  have integral := localMap v.uniformizer
    (v.integral_iff_order.mpr (by rw [v.ord_uniformizer]; exact zero_le_one))
  obtain ⟨b, hb, eq⟩ := exists_mem_D_eq_smul_dCoord w integral
  apply (w.mem_regularFormImage _).mpr
  refine ⟨_, mul_mem (localMap a ha) hb, ?_⟩
  rw [Differential.pullbackAlong_smul, show v.dCoord = D K F v.uniformizer from rfl,
    Differential.pullbackAlong_D, eq, mul_smul]

theorem main [PerfectField K] [Algebra.EssFiniteType K F'] [IsCurveOver K F']
    [∀ w : Place K F', w.DCoordGenerates]
    (Φ : F ≃ₐ[K] F') {η : Ω[F⁄K]} (hη : η ∈ regularDifferentials K F) :
    Differential.pullbackAlong (Φ : F →ₐ[K] F') η ∈ regularDifferentials K F' := by
  apply mem_regularDifferentials_iff.mpr
  intro w
  let v := pullPlace Φ w
  have form := (v.mem_regularFormImage η).mpr (mem_regularDifferentials_iff.mp hη v)
  exact (w.mem_regularFormImage _).mp (map_local_image Φ.toAlgHom v w
    (fun a => (mem_pullPlace_iff Φ w a).mp) form)

end RegPullIso

theorem _root_.AlgebraicCurve.pullbackAlong_mem_regularDifferentials_of_mem_of_algEquiv
    {K : Type*} [Field K] [PerfectField K] {F F' : Type*} [Field F] [Field F'] [Algebra K F]
      [Algebra K F']
    [Algebra.EssFiniteType K F'] [IsCurveOver K F']
    [∀ v : Place K F, v.DCoordGenerates] [∀ w : Place K F', w.DCoordGenerates]
    (Φ : F ≃ₐ[K] F') (η : Ω[F⁄K]) (hη : η ∈ regularDifferentials K F) :
    Differential.pullbackAlong (Φ : F →ₐ[K] F') η ∈ regularDifferentials K F' :=
  RegPullIso.main Φ hη

end PullbackAlong_mem_regularDifferentials_of_mem_of_algEquiv
end AlgebraicCurves.Differentials.Proofs
