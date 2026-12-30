/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimitiveRootKummerCoefficient
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension

/-! # Agreement with the original prime-coefficient primitive-root map -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology

namespace JannsenWingberg.Arithmetic

universe u

/-- At a prime exponent the general coefficient map is the original map,
with the same chosen root and the same value on every lifted residue. -/
theorem primitiveRootKummerTrivialIso_prime_hom
    (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (primitiveRootKummerTrivialIso K ⟨p, (Fact.out : p.Prime).pos⟩ hζ).hom =
      (primitiveKummerTrivialIso K p hζ).hom := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro a
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let hRoot := hζ.map_of_injective (f := algebraMap K (SeparableClosure K))
    (algebraMap K (SeparableClosure K)).injective
  change separableMuCoordinates K p hRoot (show ULift.{u} (ZMod p) from a).down =
    separableMuCoordinates K p hRoot (show ULift.{u} (ZMod p) from a).down
  rfl

end JannsenWingberg.Arithmetic
