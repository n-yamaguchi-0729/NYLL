/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.FiniteFlatKernelSpectrum
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimarySpecializationValuationMonodromy
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.GeometricConstantQuotient

/-!
# Coordinates for constant quotients of finite flat multiplication kernels

Only the multiplication kernel is required to be finite flat. The same
coordinate system gives the group law, the original torsion points, the
spectral morphism and its compatibility with change of coefficients.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra WithConv ProCGroups
open AbelianVarieties.NOSProofs.AffineHopf.Coordinates
open scoped FiniteGroupFunctions

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)
variable (P : Type u) [Fintype P] [Group P]

/-- Affine Hopf coordinates simultaneously represent the original torsion
points and produce group homomorphisms for all constant bialgebra maps. -/
theorem exists_finiteFlatDivisionSpectrum [IsFinite (G.schemeKerStr n)]
    [Flat (G.schemeKerStr n)] :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra R B),
      Module.Finite R B ∧ Module.Flat R B ∧
      ∃ (E : G.schemeKer n ≅ Spec (.of B))
        (hE : E.hom ≫ Spec.algebraMap R B = G.schemeKerStr n)
        (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
          Additive (WithConv (B →ₐ[R] T)) ≃+ torsionLevel (G.AlgPoints hc T) n),
        (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
          (a : T →ₐ[R] T') (φ : WithConv (B →ₐ[R] T)),
          (e T' (Additive.ofMul (toConv (a.comp φ.ofConv)))).val =
            AlgPoints.map a (e T (Additive.ofMul φ)).val) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)),
          (G.torsionLevelEquivAlgSchemeKerPoints hc T n (e T (Additive.ofMul φ))).val ≫ E.hom =
            Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom)) ∧
        ∀ q : (P → R) →ₐc[R] B, (G.schemeKerLaw hc n).IsHom
          (specHopfRelativeGroupLaw (R := R) (F := P → R))
          (G.schemeKerConstantMap n E hE q.toAlgHom) := by
  let b := G.schemeKerStr n
  let K := G.schemeKer n
  let : IsAffine K := isAffine_of_isAffineHom b
  let : Algebra R Γ(K, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ b.appTop).hom.toAlgebra
  let L := G.schemeKerLaw hc n
  have hL : L.IsCommutative := IsCommutative.schemeKerLaw G hc n
  obtain ⟨B, hB, hHopf, _, hFlat, _, α, pts, hpts, hmul, hnat⟩ :=
    exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom L hL.mul_comm
  let : CommRing B := hB
  let : HopfAlgebra R B := hHopf
  have hfin : Module.Finite R B := by
    have ha := RingHom.finite_algebraMap.mpr
      (inferInstance : Module.Finite R (SchemeTheory.Affine.FiniteScheme.coordinateAlgebra b))
    rw [SchemeTheory.Affine.FiniteScheme.coordinateAlgebra_algebraMap] at ha
    have : Module.Finite R Γ(K, ⊤) := RingHom.finite_algebraMap.mp ha
    exact Module.Finite.of_surjective α.symm.toLinearMap α.symm.surjective
  let : IsAffine (Over.mk b).left := inferInstanceAs (IsAffine K)
  have hb : K.isoSpec.hom ≫ Spec.algebraMap R Γ(K, ⊤) = b :=
    isoSpec_hom_comp_specMap_algebraMap (Over.mk b)
  let E := affineHopfCoordinateIso α
  have hE : E.hom ≫ Spec.algebraMap R B = b := affineHopfCoordinateIso_over α b hb
  have hP (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)) :
      (pts T φ).val ≫ E.hom = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) :=
    affineHopfCoordinateIso_point α φ.ofConv (pts T φ).val (hpts T φ)
  obtain ⟨e, he, heP⟩ :=
    UnitMultiplication.exists_originalTorsionCoordinateComparison G hc n E pts hP hmul hnat
  refine ⟨B, hB, hHopf, hfin, hFlat, E, hE, e, he, heP, fun q => ?_⟩
  exact hopfCoordinateSpecMap_isHom (G.schemeKerLaw hc n) E q
    (G.schemeKerConstantMap n E hE q.toAlgHom) rfl pts hP hmul

end GoodReductionJacobian.RelativeGroupLaw
