/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.MarkedAbelJacobiPrimaryMap

/-! # Surjective p-adic monodromy of the original tame marked curve -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val)
  (p : ℕ) [Fact p.Prime]

local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericAJ" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj)
  (Spec.algebraMap R K)

variable {U : Scheme} [IsIntegral U]
  [IsIntegral (Limits.pullback c (completeGenericBaseMap R K) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (i : U ⟶ Limits.pullback c (completeGenericBaseMap R K)) [IsOpenImmersion i]
  (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ Limits.pullback c (completeGenericBaseMap R K))
  (hxy : x ≫ i = y)

local notation "tameGroup" => π₁ᵗ(Limits.pullback.snd c (completeGenericBaseMap R K), i, x)

omit [IsProper c] in
include haj hxy in
/-- The actual tame Abel–Jacobi Tate map descends to a surjective integral map
on the original maximal abelian pro-p quotient. -/
theorem exists_surjective_tamePrimaryTateLinear
    (path : fiber y ≅ fiber genericMark)
    (h : Function.Surjective (fundamentalGroupHom genericAJ genericMark)) :
    let a := @tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
      U _ _ Ω _ _ i _ x y hxy path
    ∃ A : Additive (AbelianProPQuotient p tameGroup) →ₗ[ℤ_[p]] TateModule p (G.AlgPoints hc K),
      Function.Surjective A ∧ ∀ g,
        A (Additive.ofMul (AbelianProPQuotient.mk p tameGroup g)) =
          (originalPrimePowerTateHom (Ω := K) G hc p (a g)).toAdd := by
  intro a
  have ha : Function.Surjective a :=
    tameGenericMarkedAbelJacobiHom_surjective (K := K) (L := Ω) c G mark aj haj i x y hxy path h
  exact exists_originalPrimePowerTateLinear G hc p a ha

end AnabelianGeometry.GeometricFundamentalGroup
