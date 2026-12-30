/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Transport

/-!
# Contracting the common boundary of a pair

Choose one filling and move every boundary point in the disk towards
a marked point. Homotopy extension lets each other filling follow this
same trace, in either direction. The mark itself does not move.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Difference

open CellLift Higher.Collar Cell

variable {n : ℕ} [NeZero n] {Z : TopCat.{u}} (a : shell.{u} n) (f : ambient n ⟶ Z)

/-- The boundary trace of contraction through a given filling. -/
def trace : C(shell n, C(I, Z)) :=
  let D := disk.{u} n
  ContinuousMap.curry ⟨fun p ↦ f.hom (D (fun i ↦ mix p.2 (D.symm ((inclusion n).hom p.1) i)
    (D.symm (inclusion n a) i))), by fun_prop⟩

theorem trace_zero (b) : trace a f b 0 = f (inclusion n b) := by
  let D := disk.{u} n
  let p := line (D.symm (inclusion n b)) (D.symm (inclusion n a))
  exact congrArg f ((congrArg D p.source).trans (D.apply_symm_apply _))

theorem trace_one (b) : trace a f b 1 = f (inclusion n a) := by
  let D := disk.{u} n
  let p := line (D.symm (inclusion n b)) (D.symm (inclusion n a))
  exact congrArg f ((congrArg D p.target).trans (D.apply_symm_apply _))

theorem trace_mark (t) : trace a f a t = f (inclusion n a) := by
  let D := disk.{u} n
  let x := D.symm (inclusion n a)
  have e : line x x t = x := funext fun _ ↦ mix_self _ _
  exact congrArg f ((congrArg D e).trans (D.apply_symm_apply _))

/-- Deform a second filling to a based cube by the same trace. -/
theorem forward (g : ambient n ⟶ Z) (e : inclusion n ≫ g = inclusion n ≫ f) :
    ∃ g' : ambient n ⟶ Z, ∃ H : g.hom.Homotopy g'.hom,
      (∀ t b, H (t, inclusion n b) = trace a f b t) ∧
      ∀ b, g' (inclusion n b) = f (inclusion n a) := by
  obtain ⟨G, hG, hG'⟩ := CW.extend (∂Δ[n]).ι (Z := Z) g.hom (trace a f)
    (fun b ↦ (trace_zero a f b).trans (ConcreteCategory.congr_hom e b).symm)
  refine ⟨TopCat.ofHom ⟨fun x ↦ G x 1, by fun_prop⟩, {
    toFun := fun p ↦ G p.2 p.1
    continuous_toFun := by fun_prop
    map_zero_left := hG
    map_one_left := fun _ ↦ rfl },
    fun t b ↦ DFunLike.congr_fun (hG' b) t, fun b ↦ ?_⟩
  exact (DFunLike.congr_fun (hG' b) 1).trans (trace_one a f b)

/-- Move a based cube back along the trace to the prescribed boundary. -/
theorem backward (g' : ambient n ⟶ Z)
    (e : ∀ b, g' (inclusion n b) = f (inclusion n a)) :
    ∃ g : ambient n ⟶ Z, inclusion n ≫ g = inclusion n ≫ f ∧
      ∃ H : g.hom.Homotopy g'.hom, ∀ t b, H (t, inclusion n b) = trace a f b t := by
  let J : C(shell n, C(I, Z)) :=
    (compRightContinuousMap Z ⟨_, unitInterval.continuous_symm⟩).comp (trace a f)
  have hj (b) : J b 0 = g' (inclusion n b) := by
    change trace a f b (σ 0) = _
    rw [unitInterval.symm_zero, trace_one, e]
  obtain ⟨G, hG, hG'⟩ := CW.extend (∂Δ[n]).ι (Z := Z) g'.hom J hj
  refine ⟨TopCat.ofHom ⟨fun x ↦ G x 1, by fun_prop⟩, ConcreteCategory.hom_ext _ _ fun b ↦ ?_,
    {
      toFun := fun p ↦ G p.2 (σ p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ by rw [unitInterval.symm_zero]; rfl
      map_one_left := fun x ↦ by rw [unitInterval.symm_one]; exact hG x },
    fun t b ↦ ?_⟩
  · refine (DFunLike.congr_fun (hG' b) 1).trans ?_
    change trace a f b (σ 1) = f (inclusion n b)
    rw [unitInterval.symm_one, trace_zero]
  · refine (DFunLike.congr_fun (hG' b) (σ t)).trans ?_
    change trace a f b (σ (σ t)) = _
    rw [unitInterval.symm_symm]

end EtaleHomotopy.Difference
