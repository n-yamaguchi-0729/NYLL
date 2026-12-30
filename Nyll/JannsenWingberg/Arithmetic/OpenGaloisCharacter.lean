/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureConjugation
public import Nyll.GaloisCohomology.Topology.OpenConstantField

/-!
# Fixed fields of open subgroups and primitive roots

In characteristic zero the actual separable closure is also an algebraic closure of the
finite fixed field. This identifies the actual open subgroup with the absolute group used
by the continuous character comparison in §10 of `padic_AbsoluteGalois_Simplification.tex`.
-/

@[expose] public section

namespace JannsenWingberg.Arithmetic

variable (K : Type*) [Field K] [CharZero K]

/-- A primitive root fixed by an open subgroup is a primitive root in its finite fixed field.
Its degree is the subgroup index, and its absolute Galois group identifies with the subgroup. -/
theorem exists_open_fixedField_of_fixed_primitiveRoot
    (U : OpenSubgroup Gal(SeparableClosure K/K)) {p : ℕ}
    {ζ : SeparableClosure K} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (hFixed : ∀ σ : U, (σ : Gal(SeparableClosure K/K)) ζ = ζ) :
    ∃ E : IntermediateField K (SeparableClosure K),
      FiniteDimensional K E ∧ E.fixingSubgroup = U.toSubgroup ∧
      Module.finrank K E = U.toSubgroup.index ∧ (primitiveRoots p E).Nonempty ∧
      Nonempty (U ≃ₜ* Field.absoluteGaloisGroup E) := by
  obtain ⟨E, hFinite, hFix, eU, _⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply U
  have hIndex : Module.finrank K E = U.toSubgroup.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hFix]
  have hMem : ζ ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, hFix]
    exact (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ => hFixed ⟨σ, hσ⟩
  let ζE : E := ⟨ζ, hMem⟩
  have hζE : IsPrimitiveRoot ζE p :=
    IsPrimitiveRoot.of_map_of_injective (f := E.subtype) hζ Subtype.val_injective
  have hAlg : Algebra.IsAlgebraic E (SeparableClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) E
  have hClosure : IsAlgClosure E (SeparableClosure K) :=
    ⟨IsAlgClosure.isAlgClosed (R := K), hAlg⟩
  exact ⟨E, hFinite, hFix, hIndex, ⟨ζE, (mem_primitiveRoots hp).2 hζE⟩,
    ⟨eU.trans (KummerTheory.absoluteGaloisClosureEquiv E (SeparableClosure K))⟩⟩

end JannsenWingberg.Arithmetic
