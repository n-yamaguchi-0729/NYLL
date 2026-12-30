/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Cylinder
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Solution

/-!
# Interpolation of normalized primitives

A coboundary changing one primitive into another can be extended to
the cylinder with zero initial value. Subtracting its differential
produces a single primitive with the prescribed endpoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

theorem restrictNormalized_d (f : Y ⟶ X) (m : ℕ) (v : L.normalizedCochains.X n) :
    (L.restrictNormalized f).f m (L.normalizedCochains.d n m v) =
      (L.pullback f).normalizedCochains.d n m ((L.restrictNormalized f).f n v) :=
  ConcreteCategory.congr_hom ((L.restrictNormalized f).comm n m).symm v

/-- A normalized primitive interpolating between representatives of the same class. -/
theorem exists_cylinder_of_normalizedSolutionOf_eq (z : L.normalizedCocycles (n + 1))
    (u v : L.normalizedCochains.X n)
    (hu : L.normalizedCochains.d n (n + 1) u = z.val)
    (hv : L.normalizedCochains.d n (n + 1) v = z.val)
    (h : L.normalizedSolutionOf z u hu = L.normalizedSolutionOf z v hv) :
    ∃ H : (L.pullback (fst X Δ[1])).normalizedCochains.X n,
      (L.pullback (fst X Δ[1])).normalizedCochains.d n (n + 1) H =
        (L.restrictNormalized (fst X Δ[1])).f (n + 1) z.val ∧
      ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n H = u ∧
      ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n H = v := by
  obtain ⟨w, hw⟩ := (L.normalizedSolutionOf_eq_iff z u v hu hv).mp h
  let p := fst X Δ[1]
  let M := L.pullback p
  let t := L.cylinderEndExtension w
  have hd : M.normalizedCochains.d n (n + 1) (M.normalizedCochains.d (n - 1) n t) = 0 :=
    ConcreteCategory.congr_hom (M.normalizedCochains.d_comp_d (n - 1) n (n + 1)) t
  refine ⟨(L.restrictNormalized p).f n u - M.normalizedCochains.d (n - 1) n t, ?_, ?_, ?_⟩
  · rw [map_sub, hd, sub_zero]
    exact (L.restrictNormalized_d p (n + 1) u).symm.trans
      (congrArg ((L.restrictNormalized p).f (n + 1)) hu)
  · rw [map_sub, M.restrictNormalized_d, L.restrictNormalized_cylinderEndExtension₀,
      map_zero, sub_zero]
    exact L.restrictNormalized_fst₀ u
  · rw [map_sub, M.restrictNormalized_d, L.restrictNormalized_cylinderEndExtension₁,
      L.restrictNormalized_fst₁]
    erw [hw, sub_sub_cancel]

end EtaleHomotopy.LocalSystem
