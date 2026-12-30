/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Abel
public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom
public import Nyll.ProCGroups.GroupTheory.SplitSemidirect
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Crossed homomorphisms over a split projection -/

public section

namespace JannsenWingberg

open ContinuousCohomology ProCGroups TopRep

universe u

variable {E T : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group T] [TopologicalSpace T]

omit [IsTopologicalGroup E] in
private theorem splitCrossedHom_ext {A : TopRep.{u} ℤ E} {c d : CrossedHom A}
    (h : ∀ g, c.toFun g = d.toFun g) : c = d := by
  cases c
  cases d
  congr 1
  exact funext h

variable (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
  (A : TopRep.{u} ℤ T)

/-- A crossed homomorphism for the pulled-back action is determined by the equivariant
homomorphism on the kernel and the crossed homomorphism on the tame section. -/
noncomputable def splitCrossedHomEquiv :
    CrossedHom (TopRep.res π.toMonoidHom A) ≃
      {χ : π.toMonoidHom.ker →ₜ* Multiplicative A //
        ∀ t : T, ∀ x : π.toMonoidHom.ker,
          (χ (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (χ x).toAdd} × CrossedHom A := by
  let X := TopRep.res π.toMonoidHom A
  let P := π.toMonoidHom.ker
  let Wild := {χ : P →ₜ* Multiplicative A // ∀ (t : T) (x : P),
    (χ (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (χ x).toAdd}
  have hs_apply (t : T) : π (s t) = t := DFunLike.congr_fun hs t
  have hP (x : P) : π (x : E) = 1 := MonoidHom.mem_ker.mp x.property
  have hTrivial (x : P) (a : A) : X.ρ (x : E) a = a := by
    change A.ρ (π (x : E)) a = a
    rw [hP, map_one, one_apply_eq_self]
  have hSection (t : T) (a : A) : X.ρ (s t) a = A.ρ t a := by
    change A.ρ (π (s t)) a = A.ρ t a
    rw [hs_apply]
  let n (g : E) : P := ⟨g * (s (π g))⁻¹, MonoidHom.mem_ker.mpr (by
    change π (g * (s (π g))⁻¹) = 1
    rw [map_mul, map_inv, hs_apply, mul_inv_cancel])⟩
  have hn : Continuous n :=
    (continuous_id.mul (s.continuous_toFun.comp π.continuous_toFun).inv).subtype_mk _
  have hn_p (x : P) : n (x : E) = x := Subtype.ext (by
    change (x : E) * (s (π (x : E)))⁻¹ = x
    rw [hP, map_one, inv_one, mul_one])
  have hn_s (t : T) : n (s t) = 1 := Subtype.ext (by
    change s t * (s (π (s t)))⁻¹ = 1
    rw [hs_apply, mul_inv_cancel])
  have hRecombine (g : E) : (n g : E) * s (π g) = g := inv_mul_cancel_right g _
  let action : T →* MulAut P := (MulAut.conjNormal : E →* MulAut P).comp s.toMonoidHom
  let e : P ⋊[action] T ≃* E := splitKernelSemidirectMulEquiv π.toMonoidHom s.toMonoidHom
    (MonoidHom.ext hs_apply)
  let coordinates (g : E) : P ⋊[action] T := ⟨n g, π g⟩
  have he (g : E) : e (coordinates g) = g := hRecombine g
  have hn_mul (g h : E) : n (g * h) = n g * MulAut.conjNormal (s (π g)) (n h) := by
    have hxy : coordinates (g * h) = coordinates g * coordinates h := by
      apply e.injective
      rw [he, map_mul, he, he]
    exact congrArg SemidirectProduct.left hxy
  let restrictWild (c : CrossedHom X) : P →ₜ* Multiplicative A :=
    { toFun := fun x => Multiplicative.ofAdd (c.toFun (x : E))
      map_one' := congrArg Multiplicative.ofAdd c.map_one
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (by
        change c.toFun ((x : E) * (y : E)) = c.toFun (x : E) + c.toFun (y : E)
        rw [c.map_mul, hTrivial x])
      continuous_toFun := c.continuous_toFun.comp continuous_subtypeVal }
  have hWild (c : CrossedHom X) : ∀ (t : T) (x : P),
      (restrictWild c (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (restrictWild c x).toAdd := by
    intro t x
    let y := MulAut.conjNormal (s t) x
    have hy : (y : E) * s t = s t * (x : E) := inv_mul_cancel_right _ _
    have h₁ := c.map_mul (s t) (x : E)
    have h₂ := c.map_mul (y : E) (s t)
    rw [hSection t] at h₁
    rw [hy, hTrivial y] at h₂
    exact add_right_cancel (h₂.symm.trans (h₁.trans (add_comm _ _)))
  let restrictTame (c : CrossedHom X) : CrossedHom A :=
    { toFun := fun t => c.toFun (s t)
      continuous_toFun := c.continuous_toFun.comp s.continuous_toFun
      map_mul := fun t u => by
        change c.toFun (s (t * u)) = c.toFun (s t) + A.ρ t (c.toFun (s u))
        rw [map_mul, c.map_mul, hSection t] }
  let extend (pair : Wild × CrossedHom A) : CrossedHom X :=
    { toFun := fun g => (pair.1.val (n g)).toAdd + pair.2.toFun (π g)
      continuous_toFun := by
        have hWildCont : Continuous fun g => (pair.1.val (n g)).toAdd :=
          pair.1.val.continuous_toFun.comp hn
        exact hWildCont.add (pair.2.continuous_toFun.comp π.continuous_toFun)
      map_mul := fun g h => by
        change (pair.1.val (n (g * h))).toAdd + pair.2.toFun (π (g * h)) =
          ((pair.1.val (n g)).toAdd + pair.2.toFun (π g)) +
            A.ρ (π g) ((pair.1.val (n h)).toAdd + pair.2.toFun (π h))
        rw [hn_mul, map_mul pair.1.val, toAdd_mul, pair.1.property,
          map_mul π, pair.2.map_mul, map_add]
        abel }
  refine
    { toFun := fun c => (⟨restrictWild c, hWild c⟩, restrictTame c)
      invFun := extend
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    apply splitCrossedHom_ext
    intro g
    change c.toFun (n g : E) + c.toFun (s (π g)) = c.toFun g
    have h := c.map_mul (n g : E) (s (π g))
    rw [hRecombine, hTrivial] at h
    exact h.symm
  · intro pair
    apply Prod.ext
    · apply Subtype.ext
      apply ContinuousMonoidHom.ext
      intro x
      apply Multiplicative.toAdd.injective
      change (pair.1.val (n (x : E))).toAdd + pair.2.toFun (π (x : E)) = (pair.1.val x).toAdd
      rw [hn_p, hP, pair.2.map_one, add_zero]
    · apply splitCrossedHom_ext
      intro t
      change (pair.1.val (n (s t))).toAdd + pair.2.toFun (π (s t)) = pair.2.toFun t
      rw [hn_s, hs_apply, map_one, toAdd_one, zero_add]

@[simp] theorem splitCrossedHomEquiv_apply_wild (c : CrossedHom (TopRep.res π.toMonoidHom A))
    (x : π.toMonoidHom.ker) :
    ((splitCrossedHomEquiv π s hs A c).1.val x).toAdd = c.toFun (x : E) := by
  unfold splitCrossedHomEquiv
  rfl

@[simp] theorem splitCrossedHomEquiv_apply_tame (c : CrossedHom (TopRep.res π.toMonoidHom A))
    (t : T) : (splitCrossedHomEquiv π s hs A c).2.toFun t = c.toFun (s t) := by
  unfold splitCrossedHomEquiv
  rfl

end JannsenWingberg
