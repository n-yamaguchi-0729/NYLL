/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension

/-! # Primitive-root coordinates for the Kummer class of a character -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ContinuousCohomology KummerTheory

namespace JannsenWingberg.Arithmetic

/-- The Kummer class of a residue-valued character in a specified primitive-root coordinate. -/
noncomputable abbrev primitiveKummerClassOfCharacter (L : Type*) [Field L]
    (p : ℕ) [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (c : ContinuousH1ZMod (p := p) (G := Gal(SeparableClosure L/L))) :
    continuousCohomology 1 (separableMuTopRep L p) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id Gal(SeparableClosure L/L))
    (primitiveKummerTrivialIso L p hζ).hom 1 (integralCharacterClass c)

end JannsenWingberg.Arithmetic
