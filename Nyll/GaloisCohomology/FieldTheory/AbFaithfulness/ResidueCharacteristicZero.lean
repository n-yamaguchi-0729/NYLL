/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianTorsionRoots
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithful
public import Nyll.GaloisCohomology.Kummer.ResidueZeroFaithfulness
public import Nyll.GaloisCohomology.Kummer.ResidueZeroFiniteRoots
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.GroupTheory.Torsion

/-!
# Ab-faithfulness in residue characteristic zero
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients
open ValuationTheory.DiscreteValuationField

universe u v

/-- Ab-faithfulness, slimness, and finiteness of every primary
root group in every finite residue extension are equivalent. -/
theorem residueZero_abFaithful_slim_iff_finitePrimePowerRoots
    {K : Type u} [Field K] (D : HenselianDVF.{u, v} K)
    [CharZero D.residueField]
    (hres : IsAbFaithful Gal(AlgebraicClosure D.residueField/D.residueField)) :
    (IsAbFaithful Gal(AlgebraicClosure K/K) ↔ IsSlim Gal(AlgebraicClosure K/K)) ∧
      (IsSlim Gal(AlgebraicClosure K/K) ↔
        ∀ (E : Type u) [Field E] [Algebra D.residueField E]
          [FiniteDimensional D.residueField E] (ℓ : ℕ),
          ℓ.Prime → Finite (CommGroup.primaryComponent Eˣ ℓ)) := by
  have hforward := finitePrimePowerRoots_of_residueZero_slim D
  have hbackward := residueZero_abFaithful_of_finitePrimePowerRoots D hres
  exact ⟨⟨isSlim_of_isAbFaithful, fun h => hbackward (hforward h)⟩,
    ⟨hforward, fun h => isSlim_of_isAbFaithful (hbackward h)⟩⟩

end AbFaithfulness
