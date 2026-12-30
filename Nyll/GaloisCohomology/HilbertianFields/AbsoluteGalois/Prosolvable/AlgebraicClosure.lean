/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.KernelRecognition
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Nyll.ValuedFieldTheory.Valuation.Completion.SeparableClosureAutTopology

/-!
# Prosolvability and the algebraic-closure model

Restriction to the separable closure identifies the absolute Galois
group defined using an algebraic closure with the group in the
separable-closure model, including over imperfect fields.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {K : Type*} [Field K]

/-- The absolute Galois group of a Hilbertian field in Mathlib's
algebraic-closure model is not prosolvable. -/
theorem IsHilbertian.absolute_not_prosolvable (hK : IsHilbertian K) :
    ¬ HasOpenNormalBasisInClass solvable (Field.absoluteGaloisGroup K) := by
  let e : Field.absoluteGaloisGroup K ≃ₜ* Gal(SeparableClosure K/K) :=
    ValuationTheory.Completion.separableClosureAutContinuousEquiv K
  exact fun hs ↦ hK.not_prosolvable (SeparableClosure K) (hs.ofContinuousMulEquiv e)

/-- In the algebraic-closure model, no nontrivial normal subgroup of
the absolute Galois group of a Hilbertian field is contained in a
subgroup with a prosolvable basis. -/
theorem IsHilbertian.absolute_normal_eq_bot_of_le_prosolvable (hK : IsHilbertian K)
    {N H : Subgroup (Field.absoluteGaloisGroup K)} [N.Normal] (hle : N ≤ H)
    (hs : HasOpenNormalBasisInClass solvable H) : N = ⊥ := by
  let e : Field.absoluteGaloisGroup K ≃ₜ* Gal(SeparableClosure K/K) :=
    ValuationTheory.Completion.separableClosureAutContinuousEquiv K
  have h := hK.le_ker_of_le_prosolvable e.toContinuousMonoidHom e.surjective.denseRange hle hs
  exact bot_unique fun _ hx ↦ Subgroup.mem_bot.mpr (e.injective
    ((MonoidHom.mem_ker.mp (h hx)).trans (map_one e).symm))

end HilbertianFields
