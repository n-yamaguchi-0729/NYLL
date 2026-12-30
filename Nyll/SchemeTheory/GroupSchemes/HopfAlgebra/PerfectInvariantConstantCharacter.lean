/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.PerfectInvariantPointDescent
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FiniteGroupFunctions
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Constant quotients of finite group schemes over a perfect field

The original special fibre need not be reduced. The descended map to a
constant group respects the group law, since maps to the constant scheme
are determined on geometric points of the product as well.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct FiniteGroupFunctions
open WithConv

namespace SchemeTheory.InvariantPointDescent

universe u

variable {k Ω A : Type u} [Field k] [Field Ω] [CommRing A]
variable [Algebra k Ω] [Bialgebra k A]

private theorem eval_comul_of_tensor_point (t : (A ⊗[k] A) →ₐ[k] Ω) (a : A) :
    t (Coalgebra.comul (R := k) a) =
      (toConv (t.comp Algebra.TensorProduct.includeLeft) *
        toConv (t.comp Algebra.TensorProduct.includeRight)) a := by
  let x : A →ₐ[k] Ω := t.comp Algebra.TensorProduct.includeLeft
  let y : A →ₐ[k] Ω := t.comp Algebra.TensorProduct.includeRight
  have ht : Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _) = t := by
    apply Algebra.TensorProduct.ext
    · rw [Algebra.TensorProduct.lift_comp_includeLeft]
    · change (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)).comp
        Algebra.TensorProduct.includeRight = y
      exact Algebra.TensorProduct.lift_comp_includeRight' x y _
  change t (Coalgebra.comul a) = (toConv x * toConv y) a
  rw [AlgHom.convMul_apply, ht]

variable [PerfectField k] [Module.Finite k A] [IsSepClosed Ω] [IsGalois k Ω]
variable {G : Type u} [Fintype G] [Monoid G]

local notation "T" => A →ₐ[k] Ω
local notation "F" => G → k

/-- An invariant character on the geometric points of a finite, possibly
nonreduced, group scheme descends to a bialgebra map over the perfect base. -/
theorem exists_perfect_bialgebraPullback (χ : WithConv T →* G)
    (hχ : ∀ (σ : Ω ≃ₐ[k] Ω) (x : T), χ (toConv (σ.toAlgHom.comp x)) = χ (toConv x)) :
    ∃ g : F →ₐc[k] A, ∀ (a : F) (x : WithConv T),
      x ((g : F →ₐ[k] A) a) = algebraMap k Ω (a (χ x)) := by
  obtain ⟨g, hg⟩ := exists_constantPullback_of_invariant (fun x : T => χ (toConv x)) hχ
  let ev : G →* WithConv (F →ₐ[k] Ω) := FiniteGroupFunctions.evalMonoidHom k G
  have hev (x : WithConv T) : toConv (x.ofConv.comp g) = ev (χ x) :=
    WithConv.ext (AlgHom.ext fun a => hg a x.ofConv)
  have hε : (Bialgebra.counitAlgHom k A).comp g = Bialgebra.counitAlgHom k F := by
    apply AlgHom.ext
    intro a
    apply (algebraMap k Ω).injective
    have h := DFunLike.congr_fun (congrArg WithConv.ofConv (hev 1)) a
    change (1 : WithConv T) (g a) = ev (χ 1) a at h
    rw [map_one, map_one, AlgHom.convOne_apply, AlgHom.convOne_apply] at h
    exact h
  have hΔ : (Algebra.TensorProduct.map g g).comp (Bialgebra.comulAlgHom k F) =
      (Bialgebra.comulAlgHom k A).comp g := by
    apply algHom_ext_of_geometric_evaluations (Ω := Ω)
    intro a t
    let x : T := t.comp Algebra.TensorProduct.includeLeft
    let y : T := t.comp Algebra.TensorProduct.includeRight
    have h := eval_comul_of_tensor_point (t.comp (Algebra.TensorProduct.map g g)) a
    rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft, ← AlgHom.comp_assoc,
      AlgHom.comp_assoc t (Algebra.TensorProduct.map g g) Algebra.TensorProduct.includeRight,
      Algebra.TensorProduct.map_comp_includeRight, ← AlgHom.comp_assoc t
        Algebra.TensorProduct.includeRight g] at h
    change t (Algebra.TensorProduct.map g g (Coalgebra.comul a)) = t (Coalgebra.comul (g a))
    calc
      _ = (toConv (x.comp g) * toConv (y.comp g)) a := h
      _ = ev (χ (toConv x * toConv y)) a := by
        rw [hev (toConv x), hev (toConv y), map_mul, map_mul]
      _ = (toConv x * toConv y) (g a) := by rw [← hev]; rfl
      _ = _ := (eval_comul_of_tensor_point t _).symm
  exact ⟨BialgHom.ofAlgHom g hε hΔ, fun a x => hg a x.ofConv⟩

end SchemeTheory.InvariantPointDescent
