/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationDual
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-! # Hyperbolic forms with the native twisted linear-Hom action -/

@[expose] public section

namespace Representation

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]
  (τ : Representation k G k) (ρ : Representation k G V) (σ : Representation k G W)

/-- The hyperbolic representation is the original representation times its
linear dual with coefficient action `τ`. -/
noncomputable abbrev hyperbolic := ρ.prod (ρ.linHom τ)

/-- The alternating evaluation form on a hyperbolic module. -/
def hyperbolicForm (x y : V × Module.Dual k V) : k := y.2 x.1 - x.2 y.1

/-- Isomorphisms transport twisted duals contravariantly. -/
def Equiv.linHomCongrRight (e : ρ.Equiv σ) : (σ.linHom τ).Equiv (ρ.linHom τ) := by
  refine Representation.Equiv.mk e.toLinearEquiv.dualMap fun g => ?_
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change τ g (f (σ g⁻¹ (e x))) = τ g (f (e (ρ g⁻¹ x)))
  exact congrArg (fun z => τ g (f z)) (DFunLike.congr_fun (e.isIntertwining' g⁻¹) x).symm

/-- An equivalence of the first factors induces an equivalence of their hyperbolic modules. -/
noncomputable def hyperbolicCongr (e : ρ.Equiv σ) : (hyperbolic τ ρ).Equiv (hyperbolic τ σ) :=
  e.prodCongr (Equiv.linHomCongrRight τ σ ρ e.symm)

/-- The hyperbolic equivalence induced from the first factor preserves the form. -/
theorem hyperbolicCongr_form (e : ρ.Equiv σ) (x y : V × Module.Dual k V) :
    hyperbolicForm (hyperbolicCongr τ ρ σ e x) (hyperbolicCongr τ ρ σ e y) =
      hyperbolicForm x y := by
  change y.2 (e.symm (e x.1)) - x.2 (e.symm (e y.1)) = y.2 x.1 - x.2 y.1
  rw [e.symm_apply_apply, e.symm_apply_apply]

section Flip

variable [FiniteDimensional k V]

/-- Evaluation identifies a finite-dimensional representation with its twice twisted dual. -/
noncomputable def twistedDoubleDualEquiv : ρ.Equiv ((ρ.linHom τ).linHom τ) := by
  refine Representation.Equiv.mk (Module.evalEquiv k V) fun g => ?_
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro f
  change f (ρ g x) = τ g (τ g⁻¹ (f (ρ (g⁻¹)⁻¹ x)))
  rw [inv_inv, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Switching the two hyperbolic factors, with one sign, is equivariant. -/
noncomputable def hyperbolicFlip : (hyperbolic τ ρ).Equiv (hyperbolic τ (ρ.linHom τ)) := by
  let e := twistedDoubleDualEquiv τ ρ
  let f := (LinearEquiv.skewSwap k V (Module.Dual k V)).trans
    ((LinearEquiv.refl k _).prodCongr e.toLinearEquiv)
  refine Representation.Equiv.mk f fun g => ?_
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change -(ρ.linHom τ) g x.2 = (ρ.linHom τ) g (-x.2)
    exact (map_neg _ _).symm
  · change e (ρ g x.1) = (ρ.linHom τ |>.linHom τ) g (e x.1)
    exact DFunLike.congr_fun (e.isIntertwining' g) x.1

/-- The signed evaluation flip preserves the alternating form. -/
theorem hyperbolicFlip_form (x y : V × Module.Dual k V) :
    hyperbolicForm (hyperbolicFlip τ ρ x) (hyperbolicFlip τ ρ y) =
      hyperbolicForm x y := by
  change (-x.2) y.1 - (-y.2) x.1 = y.2 x.1 - x.2 y.1
  rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_sub_neg]

end Flip

/-- The hyperbolic construction carries a product to the orthogonal sum of the two
hyperbolic representations. -/
noncomputable def hyperbolicProdEquiv :
    (hyperbolic τ (ρ.prod σ)).Equiv ((hyperbolic τ ρ).prod (hyperbolic τ σ)) := by
  let split : Module.Dual k (V × W) ≃ₗ[k] Module.Dual k V × Module.Dual k W :=
    (LinearMap.coprodEquiv k).symm
  let f := (LinearEquiv.refl k (V × W)).prodCongr split
  let e := f.trans (LinearEquiv.prodProdProdComm k V W (Module.Dual k V) (Module.Dual k W))
  refine Representation.Equiv.mk e fun g => ?_
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro z
      change τ g (x.2 (ρ g⁻¹ z, σ g⁻¹ 0)) = τ g (x.2 (ρ g⁻¹ z, 0))
      rw [map_zero]
  · apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro z
      change τ g (x.2 (ρ g⁻¹ 0, σ g⁻¹ z)) = τ g (x.2 (0, σ g⁻¹ z))
      rw [map_zero]

/-- The product equivalence carries the form to the sum of the two factor forms. -/
theorem hyperbolicProdEquiv_form (x y : (V × W) × Module.Dual k (V × W)) :
    hyperbolicForm (hyperbolicProdEquiv τ ρ σ x).1 (hyperbolicProdEquiv τ ρ σ y).1 +
      hyperbolicForm (hyperbolicProdEquiv τ ρ σ x).2 (hyperbolicProdEquiv τ ρ σ y).2 =
        hyperbolicForm x y := by
  change (y.2 (x.1.1, 0) - x.2 (y.1.1, 0)) + (y.2 (0, x.1.2) - x.2 (0, y.1.2)) =
    y.2 x.1 - x.2 y.1
  have hsum (a : V × W) (f : Module.Dual k (V × W)) : f a = f (a.1, 0) + f (0, a.2) := by
    have ha : (a.1, 0) + (0, a.2) = a := Prod.ext (add_zero _) (zero_add _)
    exact (congrArg f ha).symm.trans (map_add f _ _)
  rw [hsum x.1 y.2, hsum y.1 x.2]
  abel

end Representation
