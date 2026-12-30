/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.HyperbolicRepresentation
import Nyll.JannsenWingberg.FiniteAlgebra.FittingCommonSummand
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRepresentationCancellation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The underlying finite representation determines the hyperbolic form -/

public section

namespace Representation

open Function

universe u v w

variable {k : Type u} [Field k] {G : Type v} [Group G] (τ : Representation k G k)

private theorem finite_linearDual {M : Type*} [AddCommGroup M] [Module k M] [Finite M] :
    Finite (Module.Dual k M) := by
  classical
  let : FiniteDimensional k M := Module.Finite.of_finite
  exact Finite.of_equiv M (Module.Basis.ofVectorSpace k M).toDualEquiv.toEquiv

private noncomputable def hyperbolicProductTransport
    {A B S : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup S] [Module k S] {α : Representation k G A} {β : Representation k G B}
    {σ : Representation k G S} (e : (α.prod β).Equiv σ) :
    ((hyperbolic τ α).prod (hyperbolic τ β)).Equiv (hyperbolic τ σ) :=
  (hyperbolicProdEquiv τ α β).symm.trans (hyperbolicCongr τ (α.prod β) σ e)

private theorem hyperbolicProductTransport_form
    {A B S : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup S] [Module k S] {α : Representation k G A} {β : Representation k G B}
    {σ : Representation k G S} (e : (α.prod β).Equiv σ)
    (x y : (A × Module.Dual k A) × (B × Module.Dual k B)) :
    hyperbolicForm (hyperbolicProductTransport τ e x) (hyperbolicProductTransport τ e y) =
      hyperbolicForm x.1 y.1 + hyperbolicForm x.2 y.2 := by
  let p := hyperbolicProdEquiv τ α β
  have hx := p.apply_symm_apply x
  have hy := p.apply_symm_apply y
  have h := hyperbolicProdEquiv_form τ α β (p.symm x) (p.symm y)
  change hyperbolicForm (p (p.symm x)).1 (p (p.symm y)).1 +
    hyperbolicForm (p (p.symm x)).2 (p (p.symm y)).2 =
    hyperbolicForm (p.symm x) (p.symm y) at h
  rw [hx, hy] at h
  exact (hyperbolicCongr_form τ (α.prod β) σ e (p.symm x) (p.symm y)).trans h.symm

/-- For finite first factors over a field, an equivariant isomorphism of
the hyperbolic representations implies an equivariant isometry of their forms. -/
theorem exists_hyperbolic_isometry_of_equiv
    {U V : Type w} [AddCommGroup U] [Module k U] [Finite U]
    [AddCommGroup V] [Module k V] [Finite V]
    (ρ : Representation k G U) (σ : Representation k G V)
    (e : (hyperbolic τ ρ).Equiv (hyperbolic τ σ)) :
    ∃ f : (hyperbolic τ ρ).Equiv (hyperbolic τ σ),
      ∀ x y, hyperbolicForm (f x) (f y) = hyperbolicForm x y := by
  induction hU : Nat.card U using Nat.strongRecOn generalizing U V with
  | ind n ih =>
    let Dρ := ρ.linHom τ
    let Dσ := σ.linHom τ
    let : FiniteDimensional k U := Module.Finite.of_finite
    let : FiniteDimensional k V := Module.Finite.of_finite
    let : Finite (Module.Dual k V) := finite_linearDual
    have hRank := e.toLinearEquiv.finrank_eq
    change Module.finrank k (U × Module.Dual k U) =
      Module.finrank k (V × Module.Dual k V) at hRank
    rw [Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq] at hRank
    have hDim : Module.finrank k U = Module.finrank k V := by omega
    have hDimDual : Module.finrank k U = Module.finrank k (Module.Dual k V) :=
      hDim.trans Subspace.dual_finrank_eq.symm
    have hCard : Nat.card U = Nat.card (Module.Dual k V) :=
      Nat.card_congr (LinearEquiv.ofFinrankEq U (Module.Dual k V) hDimDual).toEquiv
    let i := e.toIntertwiningMap.comp (IntertwiningMap.inl k ρ Dρ)
    let r := (IntertwiningMap.fst k ρ Dρ).comp e.symm.toIntertwiningMap
    let i₁ := (IntertwiningMap.fst k σ Dσ).comp i
    let i₂ := (IntertwiningMap.snd k σ Dσ).comp i
    let r₁ := r.comp (IntertwiningMap.inl k σ Dσ)
    let r₂ := r.comp (IntertwiningMap.inr k σ Dσ)
    have hSplit (x : U) : r₁ (i₁ x) + r₂ (i₂ x) = x := by
      change r ((i x).1, 0) + r (0, (i x).2) = x
      rw [← map_add]
      have hi : ((i x).1, 0) + (0, (i x).2) = i x :=
        Prod.ext (add_zero _) (zero_add _)
      rw [hi]
      exact congrArg Prod.fst (e.symm_apply_apply (x, 0))
    rcases equiv_or_exists_commonSummand_of_splitPair i₁ i₂ r₁ r₂ hSplit hCard with h | h
    · obtain ⟨d⟩ := h
      let c := hyperbolicCongr τ ρ Dσ d
      let s := hyperbolicFlip τ σ
      let f := c.trans s.symm
      refine ⟨f, fun x y => ?_⟩
      have hx : s (f x) = c x := s.apply_symm_apply (c x)
      have hy : s (f y) = c y := s.apply_symm_apply (c y)
      exact (hyperbolicFlip_form τ σ (f x) (f y)).symm.trans
        ((congrArg₂ hyperbolicForm hx hy).trans (hyperbolicCongr_form τ ρ Dσ d x y))
    · obtain ⟨C, K, L, ⟨eU⟩, ⟨eV⟩, hlt⟩ := h
      let ρC := C.toRepresentation
      let ρK := K.toRepresentation
      let ρL := L.toRepresentation
      let : Finite C.toSubmodule := Finite.of_injective Subtype.val Subtype.coe_injective
      let : Finite K.toSubmodule := Finite.of_injective Subtype.val Subtype.coe_injective
      let : Finite L.toSubmodule := Finite.of_injective Subtype.val Subtype.coe_injective
      let : Finite (Module.Dual k C.toSubmodule) := finite_linearDual
      let : Finite (Module.Dual k K.toSubmodule) := finite_linearDual
      let : Finite (Module.Dual k L.toSubmodule) := finite_linearDual
      let eUH := hyperbolicProductTransport τ eU
      let eVH := hyperbolicProductTransport τ eV
      have hSmall := nonempty_equiv_of_prod_left (eUH.trans (e.trans eVH.symm))
      obtain ⟨eKL⟩ := hSmall
      have hKn : Nat.card K.toSubmodule < n := hU ▸ hlt
      obtain ⟨fKL, hfKL⟩ := ih (Nat.card K.toSubmodule) hKn ρK ρL eKL rfl
      let join := (Representation.Equiv.refl (hyperbolic τ ρC)).prodCongr fKL
      let f := (eUH.symm.trans join).trans eVH
      refine ⟨f, fun x y => ?_⟩
      let x' := eUH.symm x
      let y' := eUH.symm y
      calc
        hyperbolicForm (f x) (f y) = hyperbolicForm (eVH (join x')) (eVH (join y')) := rfl
        _ = hyperbolicForm x'.1 y'.1 + hyperbolicForm (fKL x'.2) (fKL y'.2) :=
          hyperbolicProductTransport_form τ eV (join x') (join y')
        _ = hyperbolicForm x'.1 y'.1 + hyperbolicForm x'.2 y'.2 :=
          congrArg (hyperbolicForm x'.1 y'.1 + ·) (hfKL x'.2 y'.2)
        _ = hyperbolicForm x y := (hyperbolicProductTransport_form τ eU x' y').symm.trans
          (congrArg₂ hyperbolicForm (eUH.apply_symm_apply x) (eUH.apply_symm_apply y))

end Representation
