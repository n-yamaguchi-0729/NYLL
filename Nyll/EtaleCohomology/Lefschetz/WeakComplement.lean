/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantRestriction
public import Nyll.EtaleCohomology.Duality.CompactSupport
public import Nyll.EtaleCohomology.Lefschetz.WeakCoefficients
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Weak Lefschetz from vanishing on the open complement

Use the module open-closed sequence only at the first coefficient level.
The higher levels are obtained from short exact sequences of *abelian*
coefficient sheaves. Thus no perfect pairing over a non-field is needed here.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology.Lefschetz

variable {X Y U : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (v : U ⟶ X) [IsOpenImmersion v] (hv : Set.range v.base = (Set.range j.base)ᶜ)

include hv

/-- In the open-closed sequence for constant coefficients, vanishing for
extension by zero gives injectivity and surjectivity of the NYLL pullback
in the relevant degrees. -/
theorem constantRestriction_of_openComplement (Λ : Type) [CommRing Λ] (q : ℕ) :
    let A := constantModuleSheaf Λ X.smallEtaleTopology
    let J := (etaleModuleExtensionByZero.{u, 0} Λ v).obj
      (constantModuleSheaf Λ U.smallEtaleTopology)
    let r := constantCohomologyPullback j (AddCommGrpCat.of (ULift.{u} Λ)) q
    (Subsingleton (Ext.{u + 1} A J q) → Function.Injective r) ∧
    (Subsingleton (Ext.{u + 1} A J (q + 1)) → Function.Surjective r) := by
  let A := constantModuleSheaf Λ X.smallEtaleTopology
  let B := constantModuleSheaf Λ U.smallEtaleTopology
  let V := etaleModuleExtensionByZero.{u, 0} Λ v
  let R := etaleModuleRestriction.{u, 0} Λ v
  let e : B ≅ R.obj A :=
    ((etaleModuleInverseImageConstantIso.{u, 0} Λ v).app
      (ModuleCat.of Λ (ULift.{u + 1} Λ))).symm ≪≫ (etaleModuleInverseImageRestrictionIso Λ v).app A
  have htr (a : ℕ) (h : Subsingleton (Ext.{u + 1} A (V.obj B) a)) :
      Subsingleton (Ext.{u + 1} A (V.obj (R.obj A)) a) :=
    (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso (X := A) (V.map e.hom) a).2.subsingleton
  have h := Duality.restriction_of_openComplement Λ j v hv A q
  have hc := constantCohomologyPullback_of_etaleModuleExtRestriction j Λ q
  exact ⟨fun hi => hc.1 (h.1 (htr q hi)), fun hs => hc.2 (h.2 (htr (q + 1) hs))⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] {m : ℕ}
    (hvan : ∀ q : ℕ, q ≤ m →
      Subsingleton (Ext.{u + 1} (constantModuleSheaf (ZMod ℓ) X.smallEtaleTopology)
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) v).obj
          (constantModuleSheaf (ZMod ℓ) U.smallEtaleTopology)) q))

include hvan

/-- All finite levels from compact support vanishing through degree `m`
with coefficients in the prime field. -/
theorem weakLefschetz_finiteLevel_of_openComplement (r : ℕ) :
    (∀ q, q ≤ m → Function.Injective (finiteLevelCohomologyPullback ℓ j r q)) ∧
    (∀ q, q < m → Function.Surjective (finiteLevelCohomologyPullback ℓ j r q)) := by
  have e : ellPowerCoefficients.{u} ℓ 0 = AddCommGrpCat.of (ULift.{u} (ZMod ℓ)) :=
    congrArg (fun n => AddCommGrpCat.of (ULift.{u} (ZMod n))) (pow_one ℓ)
  apply weakLefschetz_finiteLevel_of_mod
  · intro q hq
    change Function.Injective (constantCohomologyPullback j (ellPowerCoefficients ℓ 0) q)
    rw [e]
    exact (constantRestriction_of_openComplement j v hv (ZMod ℓ) q).1 (hvan q hq)
  · intro q hq
    change Function.Surjective (constantCohomologyPullback j (ellPowerCoefficients ℓ 0) q)
    rw [e]
    exact (constantRestriction_of_openComplement j v hv (ZMod ℓ) q).2 (hvan (q + 1) hq)

omit hv hvan in
/-- Integral and rational restriction are injective in degree `m` and
bijective in all smaller degrees once this holds for every finite level. -/
theorem weakLefschetz_adic_of_finiteLevel {Z T : Scheme.{u}} (f : T ⟶ Z)
    (h : ∀ r, (∀ q, q ≤ m → Function.Injective (finiteLevelCohomologyPullback ℓ f r q)) ∧
      (∀ q, q < m → Function.Surjective (finiteLevelCohomologyPullback ℓ f r q))) :
    (Function.Injective (ellAdicCohomologyPullback ℓ f m) ∧
      Function.Injective (rationalEllAdicCohomologyPullback ℓ f m)) ∧
    ∀ q, q < m → Function.Bijective (ellAdicCohomologyPullback ℓ f q) ∧
      Function.Bijective (rationalEllAdicCohomologyPullback ℓ f q) := by
  have hi (r : ℕ) := (h r).1 m le_rfl
  refine ⟨⟨injective_ellAdicCohomologyPullback_of_finiteLevel ℓ f m hi,
    injective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ f m hi⟩, ?_⟩
  intro q hq
  have hb (r : ℕ) : Function.Bijective (finiteLevelCohomologyPullback ℓ f r q) :=
    ⟨(h r).1 q hq.le, (h r).2 q hq⟩
  exact ⟨bijective_ellAdicCohomologyPullback_of_finiteLevel ℓ f q hb,
    bijective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ f q hb⟩

end EtaleCohomology.Lefschetz
