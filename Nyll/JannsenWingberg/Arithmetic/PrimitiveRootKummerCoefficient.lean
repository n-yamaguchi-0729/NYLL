/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates
public import Nyll.GaloisCohomology.Kummer.Concrete.FiniteGeneration
public import Nyll.GaloisCohomology.Kummer.Concrete.FiniteCharacterEquiv
public import Nyll.GaloisCohomology.ProP.TrivialZModP
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv

/-! # The specified primitive-root coefficient at every positive exponent -/

@[expose] public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology
open ContinuousCohomology KummerTheory
open scoped ContRepresentation

namespace JannsenWingberg.Arithmetic

universe u

variable (K : Type u) [Field K] (n : ℕ+)

/-- The root chosen in the original base field identifies the trivial cyclic
coefficient with the actual roots-of-unity coefficient, without requiring n
to be prime. -/
noncomputable def primitiveRootKummerTrivialIso {ζ : K} (hζ : IsPrimitiveRoot ζ (n : ℕ)) :
    trivialIntegralZModPLifted n Gal(SeparableClosure K/K) ≅ separableMuTopRep K n := by
  let : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  let Ω := SeparableClosure K
  let G := Gal(Ω/K)
  let T := trivialIntegralZModPLifted n G
  let M := separableMuTopRep K n
  let : DiscreteTopology T := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod (n : ℕ))))
  let : DiscreteTopology M := separableMuTopRep_discrete K n
  let hζΩ := hζ.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  let e₀ : ULift.{u} (ZMod (n : ℕ)) ≃ₗ[ℤ] ZMod (n : ℕ) := ULift.moduleEquiv
  let e₁ := separableMuCoordinates K n hζΩ
  let e : T ≃ₗ[ℤ] M := (e₀.toAddEquiv.trans e₁).toIntLinearEquiv
  have hbase : (primitiveRoots (n : ℕ) K).Nonempty := ⟨ζ, (mem_primitiveRoots n.pos).mpr hζ⟩
  have hact (σ : G) (x : M) : M.ρ σ x = x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    exact nthRootsOfUnity_fixed (K := K) (L := Ω) n
      (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) n hbase)
      σ (show Additive Ωˣ from x.val).toMul (congrArg Additive.toMul x.property)
  let f : T ⟶ M := ConcreteCategory.ofHom (C := TopRep.{u} ℤ G) (X := T) (Y := M) {
    toLinearMap := e.toLinearMap
    cont := continuous_of_discreteTopology
    isIntertwining' := fun σ => by
      apply ContinuousLinearMap.ext
      intro a
      exact (hact σ (e a)).symm }
  apply discreteCoefficientIsoOfBijective f
  change Function.Bijective (fun x : T => e x)
  exact e.bijective

/-- The coefficient isomorphism evaluates in the original closure as the
corresponding power of that same specified base-field root. -/
theorem primitiveRootKummerTrivialIso_hom_apply_coe {ζ : K}
    (hζ : IsPrimitiveRoot ζ (n : ℕ)) (z : ZMod (n : ℕ)) :
    ((show Additive (SeparableClosure K)ˣ from
      ((primitiveRootKummerTrivialIso K n hζ).hom (ULift.up z)).val).toMul :
        SeparableClosure K) = (algebraMap K (SeparableClosure K) ζ) ^ z.val := by
  let : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  exact separableMuCoordinates_apply_coe K n
    (hζ.map_of_injective (f := algebraMap K (SeparableClosure K))
      (algebraMap K (SeparableClosure K)).injective) z

end JannsenWingberg.Arithmetic
