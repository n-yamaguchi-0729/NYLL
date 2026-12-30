/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePairingDevissage

/-! # Injectivity of the degree-two map from surjectivity on the invariant Tate dual -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ContinuousCohomology LocalFieldTheory TopRep ClassFieldTheory.Brauer
open scoped ValuativeRel

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "Mu" => separableMuTopRep K n
local notation "D" A:arg => discreteLinearDual (R := ℤ) (G := Γabs) A Mu

attribute [local instance] separableAbsoluteGalois_locallyCompact

/-- If all invariant characters of the source factor through the coefficient map, its
degree-two cohomology map is injective whenever the source Tate pairing is left nondegenerate. -/
theorem h2_map_injective_of_invariantDual_surjective
    {A B : TopRep.{u} ℤ Γabs} [DiscreteTopology A] [DiscreteTopology B] (f : A ⟶ B)
    (hn : ((n : ℕ) : K) ≠ 0)
    (hPerfect : Function.Injective (localTatePairingTwoAdjoint K n A hn))
    (hDual : Function.Surjective
      ((TopRep.invariantsFunctor ℤ Γabs).map (discreteLinearDualPullback Mu f))) :
    Function.Injective (map (ContinuousMonoidHom.id Γabs) f 2) := by
  let fD : D B ⟶ D A := discreteLinearDualPullback (R := ℤ) (G := Γabs) Mu f
  intro x x' hxx'
  apply hPerfect
  apply AddMonoidHom.ext
  intro y
  obtain ⟨z, hz⟩ := hDual ((zeroIso (D A)).hom y)
  let y' := (zeroIso (D B)).inv z
  have hLift : map (ContinuousMonoidHom.id Γabs) fD 0 y' = y := by
    apply (ConcreteCategory.bijective_of_isIso (zeroIso (D A)).hom).1
    have hNatural := ConcreteCategory.congr_hom
      (zeroIso_hom_naturality (D B) (D A) fD) y'
    change (zeroIso (D A)).hom (map (ContinuousMonoidHom.id Γabs) fD 0 y') =
      (TopRep.invariantsFunctor ℤ Γabs).map fD ((zeroIso (D B)).hom y') at hNatural
    exact hNatural.trans (by simpa only [y', Iso.inv_hom_id_apply] using hz)
  change localTatePairingTwo K n A hn x y = localTatePairingTwo K n A hn x' y
  rw [← hLift, ← localTatePairingTwo_coefficientMap K n f hn,
    ← localTatePairingTwo_coefficientMap K n f hn, hxx']

end JannsenWingberg.Arithmetic
