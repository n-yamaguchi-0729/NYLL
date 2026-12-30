/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineKummerFrames
public import Nyll.AlgebraicCurves.Models.Divisors.CartierGeneratorOrder
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq

/-! # Orders of radicands in Cartier-section trivializations -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Scheme.Modules

namespace EtaleFundamentalGroups.Kummer

/-- If a nowhere-vanishing Cartier section trivializes the target of a tensor
power isomorphism, the Kummer radicand is the inverse of the Cartier
section's coefficient in the frame induced by that isomorphism. -/
theorem exists_mul_powerRadicand_eq_one_of_section {X : Scheme.{u}} {L M : X.Modules}
    (n : ℕ) (α : L.tensorPow n ≅ M) (σ : 𝟙_ X.Modules ⟶ M) [IsIso σ]
    {U : X.Opens} (t : Γ(L, U)) (ht : IsFrameOn t U) :
    let q := α.hom.app U (tensorPowSection t n)
    ∃ b : Γ(X, U), b • q = σ.app U (unitSection U) ∧
      b * ofUnitSection U ((asIso σ).inv.app U q) = 1 := by
  intro q
  have hq : IsFrameOn q U := (ht.tensorPowSection n).map_iso α
  obtain ⟨b, hb⟩ := (hq (le_refl U) (le_refl U)).surjective (σ.app U (unitSection U))
  have hId : M.presheaf.map (homOfLE (le_refl U)).op q = q := by
    rw [Subsingleton.elim (homOfLE (le_refl U)) (𝟙 U), op_id, M.presheaf.map_id]
    rfl
  rw [hId] at hb
  change b • q = σ.app U (unitSection U) at hb
  refine ⟨b, hb, ?_⟩
  have hcancel : (asIso σ).inv.app U (σ.app U (unitSection U)) = unitSection U := by
    have h := congrArg (fun m : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules => m.app U (unitSection U))
      (asIso σ).hom_inv_id
    exact h
  calc
    b * ofUnitSection U ((asIso σ).inv.app U q) =
        ofUnitSection U (b • (asIso σ).inv.app U q) := (ofUnitSection_smul U b _).symm
    _ = ofUnitSection U ((asIso σ).inv.app U (b • q)) := by rw [Hom.app_smul]
    _ = ofUnitSection U (unitSection U) := by rw [hb, hcancel]
    _ = 1 := rfl

end EtaleFundamentalGroups.Kummer

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The function read from a Cartier section in any affine trivialization
has exactly the vanishing multiplicity of that section in the fibre. -/
theorem ord_affineCoefficient_eq_zeroSchemeMultiplicity
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) {L : M.C.Modules} (hL : Scheme.Modules.IsInvertible L)
    (s : 𝟙_ M.C.Modules ⟶ L) (hZ : (zeroSchemeIdeal s).IsInvertible)
    (U : M.C.affineOpens) [Nonempty U.val]
    (τ : L.restrict U.val.ι ≅ 𝟙_ (U.val : Scheme.{u}).Modules)
    (x : closedPoints M.C) (hx : x.val ∈ U.val) :
    (M.placeOfPoint x).ord
        (M.ffEquiv.symm (M.C.germToFunctionField U.val (coeff s U.val τ.hom))) =
      M.cartierMultiplicity (zeroSchemeIdeal s) hZ x := by
  exact M.ord_affineGenerator (zeroSchemeIdeal s) hZ U.val U.property (coeff s U.val τ.hom)
    ((hL.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s).2 U τ).1 x hx

end AlgebraicCurve.CurveModel
