/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Cohomology.EulerCharacteristic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Symmetric line bundles with positive Euler coefficient

For an involution over the base, tensor a line bundle with its pullback.
Composing the original projective map with the involution preserves finiteness.
The braiding exchanges the two factors under pullback.
-/

public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

namespace GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}

/-- Evaluate the inverse of the universal point at itself. -/
private theorem inversion_square (G : RelativeGroupLaw k π) :
    (G.inv π idPoint).val ≫ (G.inv π idPoint).val = 𝟙 X := by
  let _ := G.pointGroup π
  let x : SchemeHomOver π π := idPoint
  have ev : G.pointEvalHom (x⁻¹) x = x⁻¹ := schemeHomOverComp_id_right (x⁻¹)
  have sq : G.pointEvalHom (x⁻¹) (x⁻¹) = x :=
    (map_inv (G.pointEvalHom (x⁻¹)) x).trans ((congrArg Inv.inv ev).trans (inv_inv x))
  exact congrArg Subtype.val sq

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem finite_orbit_tensor (i : X ⟶ X) (overBase : i ≫ π = π) (sq : i ≫ i = 𝟙 X)
    {M : X.Modules} (finite : M.FiniteBySections π) :
    (M ⊗ (Scheme.Modules.pullback i).obj M).FiniteBySections π := by
  refine finite.tensor ?_
  have : IsIso i := ⟨⟨i, sq, sq⟩⟩
  obtain ⟨n, d, hd⟩ := finite
  rw [← overBase]
  exact ⟨n, d.pullAlong i, inferInstanceAs (IsFinite (i ≫ d.toProj))⟩

private theorem orbit_tensor_iso (i : X ⟶ X) (sq : i ≫ i = 𝟙 X) (M : X.Modules) :
    let F := Scheme.Modules.pullback i
    Nonempty (F.obj (M ⊗ F.obj M) ≅ M ⊗ F.obj M) := by
  intro F
  let cancel : F.obj (F.obj M) ≅ M :=
    (Scheme.Modules.pullbackAlongFactorizationIso (𝟙 X) i i sq M).symm ≪≫
      (Scheme.Modules.pullbackId X).app M
  exact ⟨Scheme.Modules.pullbackTensorObjIso i M (F.obj M) ≪≫
    whiskerLeftIso (F.obj M) cancel ≪≫ β_ (F.obj M) M⟩

/-- Symmetrize a finite presentation before computing the Euler polynomial. -/
theorem exists_isInvertible_nonempty_pullback_inv_iso_coeff_pos_forall_eulerChar_tensorPow_eq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f) (g : ℕ)
    [SmoothOfRelativeDimension g f] (𝒦 : A.OrderedAffineCover) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧
      Nonempty ((Scheme.Modules.pullback (L.inv f RelativeGroupLaw.idPoint).val).obj 𝓛 ≅ 𝓛) ∧
      ∃ q : Polynomial ℚ, 0 < q.coeff g ∧
        ∀ m : ℕ, ((toOModulePresheaf f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
  have : IsIntegral A := hA.isIntegral_of_field
  obtain ⟨M, line, finite⟩ :=
    AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections K f hA
  let i := L.inv f idPoint
  have sq := inversion_square L
  have invertible := line.tensor (line.pullback i.val)
  exact ⟨_, invertible, orbit_tensor_iso i.val sq M,
    (finite_orbit_tensor i.val i.property sq finite).eulerPolynomial_of_smooth invertible g 𝒦⟩

end GoodReductionJacobian.RelativeGroupLaw
