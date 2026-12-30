/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.OpenProjection
public import Mathlib.Topology.Covering.Basic

/-!
# A finite covering outside finitely many values
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]
variable [IsDomain A] [Module.IsTorsionFree ℂ[X] A]

/-- A finite projection from an integral affine complex curve is a
covering off a finite set. No smoothness assumption is made on the curve. -/
theorem covering_off_finite :
    ∃ s : Set ℂ, s.Finite ∧ IsCoveringMapOn (coord (A := A)) sᶜ := by
  obtain ⟨S, hS⟩ := generators (A := A)
  let bad (b : A) := {t : ℂ | ∃ x : ComplexPoint A, x.coord = t ∧
    (((minpoly ℂ[X] b).map (evalRingHom t)).derivative).eval (x.eval b) = 0}
  refine ⟨⋃ b ∈ S, bad b, S.finite_toSet.biUnion (fun b _ => finite_critical b), ?_⟩
  apply proper_coord.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun t _ => finite_coord t)
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have he (b : A) (hb : b ∈ S) :
      ∀ᶠ z : ComplexPoint A × ComplexPoint A in 𝓝 (x, x),
        z.1.coord = z.2.coord → z.1.eval b = z.2.eval b := by
    have hne : (((minpoly ℂ[X] b).map (evalRingHom x.coord)).derivative).eval (x.eval b) ≠ 0 :=
      fun h => hx (Set.mem_biUnion hb (show x.coord ∈ bad b from ⟨x, rfl, h⟩))
    have c : Continuous (fun z : ComplexPoint A × ComplexPoint A =>
        (z.1.coord, z.1.eval b, z.2.eval b)) :=
      (continuous_coord.comp continuous_fst).prodMk
        (((continuous_eval b).comp continuous_fst).prodMk ((continuous_eval b).comp continuous_snd))
    filter_upwards [(c.tendsto (x, x)).eventually (Plane.root_unique_near _ hne)] with z hz
    intro e
    apply hz (z.1.root b)
    exact e.symm ▸ z.2.root b
  have h : ∀ᶠ z : ComplexPoint A × ComplexPoint A in 𝓝 (x, x),
      z.1.coord = z.2.coord → z.1 = z.2 := by
    filter_upwards [(eventually_all_finset S).mpr he] with z hz
    exact fun e => hS _ _ fun b hb => hz b hb e
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp h
  let W := interior (U ∩ V)
  have hi : Set.InjOn coord W := by
    intro a ha b hb e
    exact hUV (a := (a, b)) ⟨(interior_subset ha).1, (interior_subset hb).2⟩ e
  exact ⟨W, interior_mem_nhds.mpr (inter_mem hU hV), .of_continuous_injective_isOpenMap
    (continuous_coord.comp continuous_subtypeVal) (Set.injOn_iff_injective.mp hi)
    (open_coord.comp isOpen_interior.isOpenMap_subtypeVal)⟩

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
