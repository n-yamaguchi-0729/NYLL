/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.Descent.AlgebraAlgHomTensorMapEq
public import Nyll.SchemeTheory.Descent.AlgebraTensorMapApplyEq
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit

/-! # Spreading an equivalence of finitely presented algebras

Under the tensor adjunction, moving a map to a later stage amounts
to postcomposing its restriction to the second factor. Each inverse
identity holds from some stage onward, so the two bounds suffice.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit

open scoped TensorProduct

universe u₀ u v w w₁ w₂

namespace AlgEquivSpreadDirected

open TensorProduct

variable {R₀ : Type u₀} [CommRing R₀]
  {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type v} [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
  (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
  {R : Type w} [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
  (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))

open Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit.AlgHomSpreadUnique

variable (A : Type w₁) [CommRing A] [Algebra R₀ A] (B : Type w₂) [CommRing B] [Algebra R₀ B]

/-- Transport through the adjunction for extending algebra maps. -/
noncomputable def relevel {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) :
    G j ⊗[R₀] A →ₐ[G j] G j ⊗[R₀] B :=
  Algebra.TensorProduct.liftEquivRight R₀ (G j) A (G j ⊗[R₀] B)
    ((stepT f B hij).comp
      ((Algebra.TensorProduct.liftEquivRight R₀ (G i) A (G i ⊗[R₀] B)).symm φ))

omit [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
theorem relevel_tmul {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (g : G j) (a :
  A) :
    relevel f A B hij φ (g ⊗ₜ[R₀] a) = (g ⊗ₜ[R₀] (1 : B)) * stepT f B hij (φ ((1 : G i) ⊗ₜ[R₀] a))
      :=
  by
    rw [relevel, Algebra.TensorProduct.liftEquivRight_apply]
    exact Algebra.TensorProduct.lift_tmul _ _ _ g a

omit [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
theorem relevel_one {i j : ι} (h : i ≤ j) (u : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (x : A) :
    relevel f A B h u (1 ⊗ₜ[R₀] x) = stepT f B h (u (1 ⊗ₜ[R₀] x)) := by
  rw [relevel_tmul, show ((1 : G j) ⊗ₜ[R₀] (1 : B)) = 1 from rfl, one_mul]

omit [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] in
theorem stage_tmul_one {i : ι} (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (g : G i) :
    φ (g ⊗ₜ[R₀] (1 : A)) = g ⊗ₜ[R₀] (1 : B) := by
  exact φ.commutes g

/-- Check a change of coefficients square just on right-hand generators. -/
theorem square_of_one {S T : Type*} [CommRing S] [CommRing T] [Algebra R₀ S] [Algebra R₀ T]
    (σ : S →ₐ[R₀] T) (u : S ⊗[R₀] A →ₐ[S] S ⊗[R₀] B) (v : T ⊗[R₀] A →ₐ[T] T ⊗[R₀] B)
    (e : ∀ x : A, v (1 ⊗ₜ[R₀] x) =
      Algebra.TensorProduct.map σ (AlgHom.id R₀ B) (u (1 ⊗ₜ[R₀] x))) (z : S ⊗[R₀] A) :
    v (Algebra.TensorProduct.map σ (AlgHom.id R₀ A) z) =
      Algebra.TensorProduct.map σ (AlgHom.id R₀ B) (u z) := by
  let a := Algebra.TensorProduct.map σ (AlgHom.id R₀ A)
  let b := Algebra.TensorProduct.map σ (AlgHom.id R₀ B)
  suffices (v.restrictScalars R₀).comp a = b.comp (u.restrictScalars R₀)
    from AlgHom.congr_fun this z
  apply Algebra.TensorProduct.ext
  · refine AlgHom.ext fun s => ?_
    change v (a (s ⊗ₜ[R₀] (1 : A))) = b (u (s ⊗ₜ[R₀] (1 : A)))
    rw [show u (s ⊗ₜ[R₀] (1 : A)) = s ⊗ₜ[R₀] (1 : B) from u.commutes s]
    exact v.commutes (σ s)
  · refine AlgHom.ext fun x => ?_
    change v (a ((1 : S) ⊗ₜ[R₀] x)) = b (u ((1 : S) ⊗ₜ[R₀] x))
    unfold a
    rw [Algebra.TensorProduct.map_tmul, map_one]
    exact e x

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] [Nonempty ι] [IsDirectedOrder ι] in
theorem relevel_stepT {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (x : G i ⊗[R₀]
  A) :
    relevel f A B hij φ (stepT f A hij x) = stepT f B hij (φ x) := by
  exact square_of_one A B (f i j hij) φ (relevel f A B hij φ) (relevel_one f A B hij φ) x

include hR in
omit [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem G fun i j h => ⇑(f i j h)] in
theorem square_relevel {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B)
    (e : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B)
    (hφ : ∀ x : G i ⊗[R₀] A, e (mapT A i x) = mapT B i (φ x)) :
    ∀ y : G j ⊗[R₀] A, e (mapT A j y) = mapT B j (relevel f A B hij φ y) := by
  refine square_of_one A B (toR j) (relevel f A B hij φ) e ?_
  intro x
  change e (1 ⊗ₜ[R₀] x) = mapT B j (relevel f A B hij φ (1 ⊗ₜ[R₀] x))
  rw [relevel_one, mapT_stepT f hR, ← hφ, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

include hR in
/-- Once the composite is the identity at the limit, all sufficiently
late transports are left inverses. -/
theorem eventually_inverse [Algebra.FiniteType R₀ A] {i : ι}
    (u : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (v : G i ⊗[R₀] B →ₐ[G i] G i ⊗[R₀] A)
    (e : ∀ x, mapT (R := R) A i (v (u x)) = mapT A i x) :
    ∃ j, ∃ a : i ≤ j, ∀ k (b : j ≤ k),
      (relevel f B A (a.trans b) v).comp (relevel f A B (a.trans b) u) = AlgHom.id _ _ := by
  obtain ⟨j, a, agree⟩ :=
    Algebra.exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit
      R₀ G f R hR A A (v.comp u) (AlgHom.id _ _) e
  refine ⟨j, a, fun k b => ?_⟩
  apply (Algebra.TensorProduct.liftEquivRight R₀ (G k) A (G k ⊗[R₀] A)).symm.injective
  refine AlgHom.ext fun x => ?_
  change relevel f B A (a.trans b) v (relevel f A B (a.trans b) u (1 ⊗ₜ[R₀] x)) = 1 ⊗ₜ[R₀] x
  rw [relevel_one, relevel_stepT]
  have h := congrArg (stepT f A b) (agree ((1 : G i) ⊗ₜ[R₀] x))
  rw [AlgHom.comp_apply, AlgHom.id_apply, stepT_stepT, stepT_stepT] at h
  rw [h, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

end AlgEquivSpreadDirected

open AlgEquivSpreadDirected
open Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit.AlgHomSpreadUnique

theorem _root_.Algebra.exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B] [Algebra.FinitePresentation R₀ B]
    (e : R ⊗[R₀] A ≃ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (e₀ : G i ⊗[R₀] A ≃ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R)
            (AlgHom.id R₀ B) (e₀ x) := by
  obtain ⟨i, u, hu⟩ :=
    Algebra.exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
      R₀ G f R hR A B e.toAlgHom
  obtain ⟨j, v, hv⟩ :=
    Algebra.exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
      R₀ G f R hR B A e.symm.toAlgHom
  obtain ⟨k, a, b⟩ := _root_.exists_ge_ge i j
  let p := relevel f A B a u
  let q := relevel f B A b v
  have hp (x : G k ⊗[R₀] A) : e (mapT A k x) = mapT B k (p x) :=
    square_relevel f hR A B a u e.toAlgHom hu x
  have hq (y : G k ⊗[R₀] B) : e.symm (mapT B k y) = mapT A k (q y) :=
    square_relevel f hR B A b v e.symm.toAlgHom hv y
  obtain ⟨l, c, left⟩ := eventually_inverse f hR A B p q (fun x => by
    rw [← hq, ← hp, AlgEquiv.symm_apply_apply])
  obtain ⟨m, d, right⟩ := eventually_inverse f hR B A q p (fun y => by
    rw [← hp, ← hq, AlgEquiv.apply_symm_apply])
  obtain ⟨n, t, s⟩ := _root_.exists_ge_ge l m
  have w := c.trans t
  exact ⟨n, AlgEquiv.ofAlgHom (relevel f A B w p) (relevel f B A w q)
    (right n s) (left n t), square_relevel f hR A B w p e.toAlgHom hp⟩

end Algebra_exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
