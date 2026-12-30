/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderWall

/-!
# Gluing normalized cochains on a cylinder

After extending the wall cochain, correct the two ends by cochains
vanishing on the wall. This constructs a common extension without
imposing a differential equation in the interior of the cylinder.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

open RelativeCylinder

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) {n : ℕ}

private theorem restrict_wall_fst (v : L.normalizedCochains.X n)
    (hv : v ∈ L.relativeGroup i n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized (i ▷ Δ[1])).f n
      ((L.restrictNormalized (fst X Δ[1])).f n v) = 0 := by
  refine (restrictNormalized_eq_zero_iff _ _ _).mpr fun a ↦ ?_
  exact (L.normalizedEval_pull _ v _).trans ((L.mem_relativeGroup_iff i v).mp hv a.1)

private theorem restrict_wall_extension (v : (L.relativeCochains i).X n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized (i ▷ Δ[1])).f n
      (L.cylinderEndExtension v.val) = 0 := by
  let M := L.pullback (fst X Δ[1])
  refine (M.restrictNormalized_eq_zero_iff _ _).mpr fun a ↦ ?_
  exact (M.mem_relativeGroup_iff _ _).mp (L.cylinderEndExtension_mem i v)
    ⟨(i ▷ Δ[1]).app _ a, Or.inl ⟨a, rfl⟩⟩

/-- A compatible triple on the wall and the two ends extends to a normalized cochain. -/
theorem exists_cylinder_cochain [Mono i] (u v : L.normalizedCochains.X n)
    (H : ((L.pullback (fst X Δ[1])).pullback (i ▷ Δ[1])).normalizedCochains.X n)
    (h₀ : (((L.pullback (fst X Δ[1])).pullback (i ▷ Δ[1])).restrictNormalized SSet.ι₀).f n H =
      (L.restrictNormalized i).f n u)
    (h₁ : (((L.pullback (fst X Δ[1])).pullback (i ▷ Δ[1])).restrictNormalized SSet.ι₁).f n H =
      (L.restrictNormalized i).f n v) :
    ∃ K : (L.pullback (fst X Δ[1])).normalizedCochains.X n,
      ((L.pullback (fst X Δ[1])).restrictNormalized (i ▷ Δ[1])).f n K = H ∧
      ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n K = u ∧
      ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n K = v := by
  let p := fst X Δ[1]
  let M := L.pullback p
  let j := i ▷ Δ[1]
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    have hi : Function.Injective (i.app m) := (mono_iff_injective _).mp inferInstance
    exact (mono_iff_injective _).mpr fun x y h ↦
      Prod.ext (hi (congrArg Prod.fst h)) (congrArg (fun p : (X ⊗ Δ[1]).obj m ↦ p.2) h)
  let E := M.extendNormalizedByZero j H
  have hE : (M.restrictNormalized j).f n E = H := M.restrictNormalized_extendByZero j H
  let r : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₀
  let s : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₁
  let U := u - r.f n E
  let V := v - s.f n E
  have hU : U ∈ L.relativeGroup i n := by
    change (L.restrictNormalized i).f n (u - r.f n E) = 0
    rw [map_sub, sub_eq_zero]
    exact h₀.symm.trans ((congrArg (((M.pullback j).restrictNormalized SSet.ι₀).f n)
      hE.symm).trans (L.restrictNormalized_wall_ι₀ i E).symm)
  have hV : V ∈ L.relativeGroup i n := by
    change (L.restrictNormalized i).f n (v - s.f n E) = 0
    rw [map_sub, sub_eq_zero]
    exact h₁.symm.trans ((congrArg (((M.pullback j).restrictNormalized SSet.ι₁).f n)
      hE.symm).trans (L.restrictNormalized_wall_ι₁ i E).symm)
  let t : (L.relativeCochains i).X n := ⟨V - U, (L.relativeGroup i n).sub_mem hV hU⟩
  let W := (L.restrictNormalized p).f n U + L.cylinderEndExtension t.val
  have hw : (M.restrictNormalized j).f n W = 0 := by
    unfold W
    rw [map_add, restrict_wall_fst L i U hU, restrict_wall_extension L i t, zero_add]
  have hr : r.f n W = U := by
    unfold W
    erw [map_add, L.restrictNormalized_fst₀, L.restrictNormalized_cylinderEndExtension₀, add_zero]
  have hs : s.f n W = V := by
    unfold W
    erw [map_add, L.restrictNormalized_fst₁, L.restrictNormalized_cylinderEndExtension₁]
    exact add_sub_cancel _ _
  refine ⟨E + W, ?_, ?_, ?_⟩
  · rw [map_add, hw, add_zero, hE]
  · change r.f n (E + W) = u
    rw [map_add, hr]
    exact add_sub_cancel _ _
  · change s.f n (E + W) = v
    rw [map_add, hs]
    exact add_sub_cancel _ _

end EtaleHomotopy.LocalSystem
