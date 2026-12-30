/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.HyperbolicModuleIsometry
public import Nyll.JannsenWingberg.FiniteAlgebra.MarkedRegularIsometry
public import Mathlib.Algebra.Field.ZMod

/-! # Matching marked functionals on the two actual hyperbolic presentations -/

public section

noncomputable section

namespace ProCGroups.FiniteAlgebra

open scoped MonoidAlgebra

universe w

variable {R G M P : Type*} {U V : Type w} [Field R] [Group G] [Finite G]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommGroup U] [Module R U] [Finite U]
  [AddCommGroup V] [Module R V] [Finite V]

/-- Two specified hyperbolic presentations of isomorphic representations give
an isometry preserving the nonzero marked functionals. The second actual form
is made perfect by the constructed isometry, without a separate perfection
assumption or any identification of independently chosen forms. -/
theorem exists_marked_isometry_of_hyperbolic_presentations {ι : Type*} [Finite ι]
    (τ : Representation R G R) (ρ : Representation R G M) (σ : Representation R G P)
    (reg : (Representation.free R G ι).Equiv ρ)
    (ρU : Representation R G U) (ρV : Representation R G V)
    (i : (Representation.hyperbolic τ ρU).Equiv ρ)
    (j : (Representation.hyperbolic τ ρV).Equiv σ) (e₀ : ρ.Equiv σ)
    (B : M ≃ₗ[R] Module.Dual R M) (C : LinearMap.BilinForm R P)
    (hI : ∀ x y, B (i x) (i y) = Representation.hyperbolicForm x y)
    (hJ : ∀ x y, C (j x) (j y) = Representation.hyperbolicForm x y)
    (N : Subgroup G) [N.Normal] [Fintype N] (hN : (Fintype.card N : R) ≠ 0)
    (η : G →* Rˣ) (hn : ∃ n : N, (η n.val : R) ≠ 1)
    (hAlt : B.toLinearMap.IsAlt)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = (η g : R) * B x y)
    (β : Module.Dual R M) (γ : Module.Dual R P) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hβAction : ∀ g x, β (ρ g x) = (η g : R) * β x)
    (hγAction : ∀ g x, γ (σ g x) = (η g : R) * γ x) :
    ∃ a : ρ.Equiv σ, (∀ x y, C (a x) (a y) = B x y) ∧ ∀ x, γ (a x) = β x := by
  let underlying := i.trans (e₀.trans j.symm)
  obtain ⟨f, hf⟩ := Representation.exists_hyperbolic_isometry_of_equiv τ ρU ρV underlying
  let e : ρ.Equiv σ := i.symm.trans (f.trans j)
  have he (x y : M) : C (e x) (e y) = B x y := by
    change C (j (f (i.symm x))) (j (f (i.symm y))) = B x y
    rw [hJ, hf]
    exact (hI (i.symm x) (i.symm y)).symm.trans
      (congrArg₂ (fun u v => B u v) (i.apply_symm_apply x) (i.apply_symm_apply y))
  let C₀ : P ≃ₗ[R] Module.Dual R P :=
    e.symm.toLinearEquiv.trans (B.trans e.symm.toLinearEquiv.dualMap)
  have hC₀ (x y : P) : C₀ x y = C x y := by
    change B (e.symm x) (e.symm y) = C x y
    exact (he (e.symm x) (e.symm y)).symm.trans
      (congrArg₂ (fun u v => C u v) (e.apply_symm_apply x) (e.apply_symm_apply y))
  obtain ⟨a, ha, hMarked⟩ := exists_marked_isometry_of_regular ρ σ reg N hN η hn
    B C₀ hAlt hB e (fun x y => (hC₀ (e x) (e y)).trans (he x y))
    β γ hβ hγ hβAction hγAction
  exact ⟨a, fun x y => (hC₀ (a x) (a y)).symm.trans (ha x y), hMarked⟩

/-- The two actual residual hyperbolic presentations construct the residual
isometry, and hence an integral equivariant isometry preserving both original
surjective marked functionals. The supplied regular charts give finiteness of
the actual first factors; the reductions, forms, and full pairing character
are retained throughout the lift. -/
theorem exists_primePower_marked_isometry_of_hyperbolic_reductions
    (p s a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {G M V P W ι : Type*} [Group G] [Finite G] [Finite ι]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup P] [Module (ZMod (p ^ s)) P]
    [AddCommGroup W] [Module (ZMod p) W]
    {U₀ U₁ : Type w} [AddCommGroup U₀] [Module (ZMod p) U₀]
    [AddCommGroup U₁] [Module (ZMod p) U₁]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (τ : Representation (ZMod (p ^ s)) G P) (υ : Representation (ZMod p) G W)
    (reg : (Representation.free (ZMod (p ^ s)) G ι).Equiv ρ)
    (regp : (Representation.free (ZMod p) G ι).Equiv σ)
    (regP : (Representation.free (ZMod (p ^ s)) G ι).Equiv τ)
    (regPp : (Representation.free (ZMod p) G ι).Equiv υ)
    (r : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (rP : P →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] W)
    (hr : Function.Surjective r) (hrP : Function.Surjective rP)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hKerP : ∀ x : P, rP x = 0 → ∃ y : P, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (hActionP : ∀ g x, rP (τ g x) = υ g (rP x))
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (hN : Nat.Coprime p (Nat.card N)) (hCard : Nat.card (G ⧸ N) = p ^ a)
    (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (C : P →ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) P)
    (hAlt : B.toLinearMap.IsAlt) (hCAlt : C.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (hCAction : ∀ g x y, C (τ g x) (τ g y) = (η g : ZMod (p ^ s)) * C x y)
    (Bp : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (hPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) =
      Bp (r x) (r y))
    (cp : W →ₗ[ZMod p] Module.Dual (ZMod p) W)
    (hCPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C x y) =
      cp (rP x) (rP y))
    (linep : Representation (ZMod p) G (ZMod p))
    (ρU : Representation (ZMod p) G U₀) (ρV : Representation (ZMod p) G U₁)
    (i : (Representation.hyperbolic linep ρU).Equiv σ)
    (j : (Representation.hyperbolic linep ρV).Equiv υ)
    (hI : ∀ x y, Bp (i x) (i y) = Representation.hyperbolicForm x y)
    (hJ : ∀ x y, cp (j x) (j y) = Representation.hyperbolicForm x y)
    (β : Module.Dual (ZMod (p ^ s)) M) (γ : Module.Dual (ZMod (p ^ s)) P)
    (hβ : Function.Surjective β) (hγ : Function.Surjective γ)
    (hβAction : ∀ g x, β (ρ g x) = (η g : ZMod (p ^ s)) * β x)
    (hγAction : ∀ g x, γ (τ g x) = (η g : ZMod (p ^ s)) * γ x) :
    ∃ f : ρ.Equiv τ, (∀ x y, C (f x) (f y) = B x y) ∧
      ∀ x, γ (f x) = β x := by
  obtain ⟨c, _⟩ := regularFunctionCoordinates σ regp
  obtain ⟨cP, _⟩ := regularFunctionCoordinates υ regPp
  let : Finite V := Finite.of_equiv (G → ι → ZMod p) c.toEquiv
  let : Finite W := Finite.of_equiv (G → ι → ZMod p) cP.toEquiv
  let : Finite U₀ := Finite.of_injective (fun x : U₀ => i (x, 0))
    (fun _ _ h => congrArg Prod.fst (i.injective h))
  let : Finite U₁ := Finite.of_injective (fun x : U₁ => j (x, 0))
    (fun _ _ h => congrArg Prod.fst (j.injective h))
  let underlying := i.trans ((regp.symm.trans regPp).trans j.symm)
  obtain ⟨f, hf⟩ :=
    Representation.exists_hyperbolic_isometry_of_equiv linep ρU ρV underlying
  let E : σ.Equiv υ := i.symm.trans (f.trans j)
  have hE (x y : V) : cp (E x) (E y) = Bp x y := by
    change cp (j (f (i.symm x))) (j (f (i.symm y))) = Bp x y
    rw [hJ, hf]
    exact (hI (i.symm x) (i.symm y)).symm.trans
      (congrArg₂ (fun u v => Bp u v) (i.apply_symm_apply x) (i.apply_symm_apply y))
  exact exists_primePower_marked_isometry_of_regular
    p s a hp2 hs ρ σ τ υ reg regp regP r rP hr hrP hKer hKerP hAction hActionP
    N hN hCard η B C hAlt hCAlt hBAction hCAction Bp hPair cp hCPair E hE
    β γ hβ hγ hβAction hγAction

end ProCGroups.FiniteAlgebra
