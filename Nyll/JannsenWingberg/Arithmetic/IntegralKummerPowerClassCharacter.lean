/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralCharacterEquiv
public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveRootKummerCoefficient
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.GaloisCohomology.ProP.TrivialZModP
public import Mathlib.Algebra.Module.ZMod
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv

/-! # The actual Kummer character equivalence over arbitrary cyclic coefficients -/

@[expose] public section

open CategoryTheory ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ClassFieldTower.Cohomology ContinuousCohomology KummerTheory

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

/-- The chosen primitive root gives the actual Kummer equivalence over Z/n,
with its original degree-one cohomology class on each field unit. -/
theorem exists_integralKummerPowerClassCharacterEquiv
    (K : Type u) [Field K] (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (n : ℕ)) :
    let _ : Module (ZMod (n : ℕ)) (Additive (PowerClassGroup K n)) :=
      powerClassZModModule K n
    ∃ e : Additive (PowerClassGroup K n) ≃ₗ[ZMod (n : ℕ)]
        ContinuousH1ZMod (p := (n : ℕ)) (G := Gal(SeparableClosure K/K)),
      ∀ a : Kˣ,
        ContinuousCohomology.map (ContinuousMonoidHom.id Gal(SeparableClosure K/K))
          (primitiveRootKummerTrivialIso K n hζ).hom 1
            (integralCharacterClass (e (Additive.ofMul (powerClass K n a)))) =
              separableKummerH1Class K n hn a := by
  intro instPower
  let G := Gal(SeparableClosure K/K)
  let c := integralCharacterClassAddEquiv (n : ℕ) G
  let i := primitiveRootKummerTrivialIso K n hζ
  let idG := ContinuousMonoidHom.id G
  let φ : TopRep.res idG (trivialIntegralZModPLifted n G) ⟶ separableMuTopRep K n := i.hom
  let m := ContinuousCohomology.map idG φ 1
  let d := c.trans (AddEquiv.ofBijective m.hom.toLinearMap.toAddMonoidHom
    (map_bijective_of_coeffIso i 1))
  let k := (separableMuH1EquivPowerClasses K n hn).toAdditive
  let e : Additive (PowerClassGroup K n) ≃+
      ContinuousH1ZMod (p := (n : ℕ)) (G := G) := k.trans d.symm
  let eL := e.toAddMonoidHom.toZModLinearMap (n : ℕ)
  refine ⟨LinearEquiv.ofBijective eL e.bijective, fun a => ?_⟩
  change m (integralCharacterClass (d.symm (k (Additive.ofMul (powerClass K n a))))) = _
  rw [← integralCharacterClassAddEquiv_apply (n : ℕ) G]
  exact d.apply_symm_apply _

end JannsenWingberg.Arithmetic
