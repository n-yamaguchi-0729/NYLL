/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.ModelPairing
import Nyll.EtaleCohomology.Lefschetz.CurveMonodromy
import Nyll.EtaleCohomology.Families.ArithmeticSite
import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilStage

/-!
# Nondegeneracy of the middle restriction pairing over a finite field closure

Descend the smooth family to an open of the affine line over a finite
field. At each closed point, proper smooth comparison supplies pointwise
purity. The curve argument and the weight comparison at the boundary
then apply to the same marked geometric fibre.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules Representation
open EtaleCohomology.Classical EtaleCohomology.Duality EtaleCohomology.Families

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
    {X Y V : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Nondegeneracy for the restriction image in the middle dimension
of a smooth member of a pencil over an algebraic closure of a finite field. -/
theorem nondegenerate_restriction_of_finite_field_closure
    (k : Type u) [Field k] [Finite k] [Algebra k K] [IsAlgClosure k K]
    (hℓ : IsUnit (ℓ : K)) (c : X ⟶ Spec (.of K)) [IsProper c]
    (m : ℕ) [SmoothOfRelativeDimension (m + 1) c]
    {M : X.Modules} (hM : IsInvertible M) (hA : @IsAmple X M hM.stacksLine)
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension m (j ≫ c)]
    {Z : Set X} (F : SmoothPencil c j Z)
    (v : V ⟶ Y) (a : V ⟶ F.W) (ha : v ≫ F.e = a ≫ F.v)
    (haxis : LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))
    (t : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (ht : Function.Injective t) :
    (LinearMap.BilinForm.restrict (tracePairing Y ℓ t (a := m) (b := m) (by omega)).flip
      (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))).Nondegenerate := by
  obtain ⟨l, hl, hlK, hfl, hcl, U, P, f, i, x, π, r, hu, hi, ho, he, hs, hsep, sx,
    hπ, hsm, sr⟩ := F.exists_arithmetic_model k
  obtain ⟨B, hU, hS, hΩ, hκ⟩ := exists_arithmetic_site U F.U.toScheme K
  let Q : B.Scheme := ⟨U, hU⟩
  let S : B.Scheme := ⟨F.U.toScheme, hS⟩
  let d : S ⟶ Q := ObjectProperty.homMk x
  let w : GeometricPoint (Spec (.of K)) := ⟨K, 𝟙 _⟩
  let τ := F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  have : IsAffine Q.obj := hu
  have : IsIntegral Q.obj := hi
  have : IsIntegral S.obj := F.integralBase
  have := F.proper
  have := F.smooth
  have := SmoothOfRelativeDimension.smooth m (j ≫ c)
  have := SmoothOfRelativeDimension.smooth 1 f
  refine nondegenerate_restriction_of_dual_injectivity k hℓ c m hM hA j F v a ha haxis
    B hS hΩ w ?_ t ht
  have him := semisimple_monodromy_affineLine (k := l) (K := K) hℓ B (Y := Q) (Z := S)
    f i he d τ sx π F.π r sr hΩ F.b w (j ≫ c) F.e F.square m hκ
  exact him.2

end EtaleCohomology.Lefschetz
