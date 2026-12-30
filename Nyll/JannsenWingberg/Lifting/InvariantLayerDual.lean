/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousDual
public import Nyll.JannsenWingberg.Lifting.TwoLayerCharacter

/-! # Invariant duals of consecutive lower central layers -/

public section

noncomputable section

namespace JannsenWingberg.LowerQCentral

open CategoryTheory TopRep
open scoped ContRepresentation

universe u

variable {Γ : Type u} [Group Γ]
variable {S W : Type*} [Group S] [Group W]
variable {Q j : ℕ}

local notation "R" => ZMod (Q ^ 2)

/-- The scalar factorization on a subgroup gives surjectivity on invariant duals of the
ambient representation. The scalar coefficient is identified by its action on that subgroup. -/
theorem surjective_layerDualPullback_invariants (hQ : Odd Q) (hj : 1 ≤ j)
    (ι : S →* Γ) (ψ : S →* W ⧸ term (G := W) Q 1) (hψ : Function.Surjective ψ)
    (θ : S →* Rˣ) (hθ : ∀ g, ∃ k : R, (θ g : R) - 1 = k * (Q : R))
    (hneg : ∃ g, (θ g : R) = 1 - (Q : R))
    {A B : TopRep.{u} ℤ Γ} (Mu : TopRep.{u} ℤ Γ) (q : B ⟶ A)
    (e : R ≃+ Mu) (hCoordinate : ∀ g x, e ((θ g : R) • x) = Mu.ρ (ι g) (e x))
    (eA : Additive (Layer (G := W) Q j) ≃+ A)
    (eB : Additive (TwoLayers (G := W) Q j) ≃+ B)
    (hq : ∀ x : term (G := W) Q j,
      q (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eA (Additive.ofMul (QuotientGroup.mk' _ x)))
    (hB : ∀ (g : S) c, ψ g = QuotientGroup.mk' (term Q 1) c → ∀ x : term (G := W) Q j,
      B.ρ (ι g) (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eB (Additive.ofMul (QuotientGroup.mk' _ (MulAut.conjNormal c x)))) :
    Function.Surjective ((TopRep.invariantsFunctor ℤ Γ).map
      (discreteLinearDualPullback Mu q)).hom := by
  let : Module ℤ A := A.hV2
  let : Module ℤ B := B.hV2
  let : Module ℤ Mu := (Mu).hV2
  intro v
  let l := discreteLinearDualMap B Mu v.val
  have hEquiv (g : Γ) (b : B) : l (B.ρ g b) = (Mu).ρ g (l b) := by
    have h := discreteLinearDualEvaluation_equivariant B Mu g b v.val
    rw [v.property g] at h
    exact h
  let f : Additive (TwoLayers (G := W) Q j) →+ R :=
    e.symm.toAddMonoidHom.comp (l.toAddMonoidHom.comp eB.toAddMonoidHom)
  have hf (g : S) (c : W) (hg : ψ g = QuotientGroup.mk' (term Q 1) c)
      (x : term (G := W) Q j) :
      characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
        (θ g : R) • characterOnTerm f (Additive.ofMul x) := by
    apply e.injective
    change e (e.symm (l (eB (Additive.ofMul (QuotientGroup.mk' _ (MulAut.conjNormal c x)))))) =
      e ((θ g : R) •
        e.symm (l (eB (Additive.ofMul (QuotientGroup.mk' _ x)))))
    rw [e.apply_symm_apply, hCoordinate,
      e.apply_symm_apply, ← hB g c hg x]
    exact hEquiv (ι g) _
  obtain ⟨φ, hφ, _⟩ := twistedCharacter_factors hQ hj ψ hψ θ hθ hneg f hf
  let L₀ : A →+ Mu := e.toAddMonoidHom.comp (φ.comp eA.symm.toAddMonoidHom)
  let L : A →ₗ[ℤ] Mu :=
    { toFun := L₀
      map_add' := L₀.map_add
      map_smul' := fun r a => by
        rw [RingHom.id_apply]
        exact (congrArg L₀ (int_smul_eq_zsmul A.hV2 r a)).trans
          ((L₀.map_zsmul r a).trans (int_smul_eq_zsmul (Mu).hV2 r (L₀ a)).symm) }
  have hFactor (b : B) : L (q b) = l b := by
    obtain ⟨z, rfl⟩ := eB.surjective b
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ z.toMul
    have hz : Additive.ofMul (QuotientGroup.mk' _ x) = z := congrArg Additive.ofMul hx
    rw [← hz, hq]
    change e (φ (eA.symm (eA (Additive.ofMul (QuotientGroup.mk' _ x))))) = _
    rw [eA.symm_apply_apply, hφ.1]
    exact e.apply_symm_apply _
  have hqSurj : Function.Surjective q := by
    intro a
    obtain ⟨z, rfl⟩ := eA.surjective a
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ z.toMul
    exact ⟨eB (Additive.ofMul (QuotientGroup.mk' _ x)),
      (hq x).trans (congrArg (fun y => eA (Additive.ofMul y)) hx)⟩
  have hLEquiv (g : Γ) (a : A) : L (A.ρ g a) = (Mu).ρ g (L a) := by
    obtain ⟨b, rfl⟩ := hqSurj a
    have hqg : q (B.ρ g b) = A.ρ g (q b) := q.hom.isIntertwining g b
    rw [← hqg, hFactor, hFactor]
    exact hEquiv g b
  let d : discreteLinearDual A Mu := L
  let w : (discreteLinearDual A Mu).invariants := ⟨d, fun g => by
    apply LinearMap.ext
    intro a
    change discreteLinearDualMap A Mu ((discreteLinearDual A Mu).ρ g d) a = L a
    refine (discreteLinearDual_action A Mu g d a).trans ?_
    change (Mu).ρ g (L (A.ρ g⁻¹ a)) = L a
    have hInverse : A.ρ g (A.ρ g⁻¹ a) = a := by
      have h := DFunLike.congr_fun (map_mul A.ρ g g⁻¹) a
      rw [mul_inv_cancel, map_one] at h
      exact h.symm
    rw [← hLEquiv, hInverse]⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change discreteLinearDualMap B Mu (discreteLinearDualPullback Mu q w.val) b = l b
  rw [discreteLinearDualPullback_apply]
  exact hFactor b

end JannsenWingberg.LowerQCentral
