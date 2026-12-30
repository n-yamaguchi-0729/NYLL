/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A primitive element controls the degrees of subextensions

If a generator of a finite extension keeps its degree under a base
change, then so does every element of the extension. In the tower
through an intermediate simple extension, neither of the two relative
degrees can increase, while their product stays constant.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Polynomial

variable {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]

private theorem degree_product_of_mem {x y : Ω} (hx : IsIntegral F x)
    (hy : IsIntegral F y) (hxy : x ∈ F⟮y⟯) :
    (minpoly F x).natDegree * (minpoly F⟮x⟯ y).natDegree = (minpoly F y).natDegree := by
  rw [← adjoin.finrank hx, ← adjoin.finrank (hy.tower_top (A := F⟮x⟯)),
    ← adjoin.finrank hy, Module.finrank_mul_finrank]
  change Module.finrank F ((F⟮x⟯⟮y⟯).restrictScalars F) = _
  rw [restrictScalars_adjoin_eq_sup, sup_eq_right.mpr (adjoin_simple_le_iff.mpr hxy)]

section Tower

variable (A : Type*) [Field A] [Algebra F A] [Algebra A Ω] [IsScalarTower F A Ω]

private theorem adjoin_simple_le_after_base_change (x : Ω) :
    F⟮x⟯ ≤ (A⟮x⟯).restrictScalars F :=
  adjoin_simple_le_iff.mpr (mem_adjoin_simple_self A x)

private theorem degree_le_after_base_change {y : Ω} (hy : IsIntegral F y) :
    (minpoly A y).natDegree ≤ (minpoly F y).natDegree :=
  (natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F A y)
    ((minpoly.monic hy).map _).ne_zero).trans_eq (natDegree_map _)

/-- Keeping a generator's minimal polynomial irreducible under base
change preserves the minimal polynomial of every element it generates. -/
theorem minpoly_map_of_mem_adjoin {x y : Ω} (hx : IsIntegral F x)
    (hy : IsIntegral F y) (hxy : x ∈ F⟮y⟯)
    (hi : Irreducible ((minpoly F y).map (algebraMap F A))) :
    (minpoly F x).map (algebraMap F A) = minpoly A x := by
  have hey := minpoly.eq_of_irreducible_of_monic hi
    (by rw [aeval_map_algebraMap, minpoly.aeval] :
      aeval y ((minpoly F y).map (algebraMap F A)) = 0) ((minpoly.monic hy).map _)
  have hd : (minpoly F y).natDegree = (minpoly A y).natDegree :=
    (natDegree_map (algebraMap F A)).symm.trans (congrArg natDegree hey)
  have hxy' : x ∈ A⟮y⟯ := adjoin_simple_le_after_base_change (F := F) A y hxy
  have hle : (minpoly A⟮x⟯ y).natDegree ≤ (minpoly F⟮x⟯ y).natDegree := by
    let : Algebra F⟮x⟯ A⟮x⟯ :=
      (IntermediateField.inclusion (adjoin_simple_le_after_base_change (F := F) A x)).toAlgebra
    have : IsScalarTower F⟮x⟯ A⟮x⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact degree_le_after_base_change _ hy.tower_top
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx.tower_top)
    ((minpoly.monic hx).map _) (minpoly.dvd_map_of_isScalarTower F A x)
  rw [natDegree_map]
  apply Nat.le_of_mul_le_mul_right _ (minpoly.natDegree_pos (hy.tower_top (A := F⟮x⟯)))
  rw [degree_product_of_mem hx hy hxy, hd, ← degree_product_of_mem hx.tower_top hy.tower_top hxy']
  exact Nat.mul_le_mul_left _ hle

end Tower

/-- Irreducibility after base change of the minimal polynomial of a
primitive element implies the same for any irreducible polynomial
having a root in its extension. -/
theorem irreducible_map_of_primitive (A : Type*) [Field A] [Algebra F A]
    {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]
    {y : E} (hy : F⟮y⟯ = ⊤)
    (hi : Irreducible ((minpoly F y).map (algebraMap F A)))
    {p : F[X]} (hp : Irreducible p) {x : E} (hx : aeval x p = 0) :
    Irreducible (p.map (algebraMap F A)) := by
  let M := AlgebraicClosure A
  let e : E →ₐ[F] M := IsAlgClosed.lift
  have hxy : e x ∈ F⟮e y⟯ := by
    have h := (F⟮y⟯.map_mem_map e (x := x)).mpr (by rw [hy]; exact mem_top)
    rw [adjoin_map, Set.image_singleton] at h
    exact h
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hyi : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have he := minpoly_map_of_mem_adjoin A (hxi.map e) (hyi.map e) hxy
    (by rw [minpoly.algHom_eq e e.injective]; exact hi)
  rw [minpoly.algHom_eq e e.injective] at he
  have ha := (minpoly.irreducible hxi).associated_of_dvd hp (minpoly.dvd F x hx)
  apply (ha.map (Polynomial.mapRingHom (algebraMap F A))).irreducible_iff.mp
  change Irreducible ((minpoly F x).map (algebraMap F A))
  rw [he]
  exact minpoly.irreducible (hxi.map e).tower_top

end HilbertianFields
