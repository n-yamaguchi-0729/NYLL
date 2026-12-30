/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.RationalAdicCup
public import Nyll.EtaleCohomology.Lefschetz.InvariantEdge
public import Nyll.EtaleCohomology.Classical.FiniteLevelLinearity

/-!
# Transport from finite coefficients to rational cohomology

Compatible additive comparisons need no freeness hypotheses. They
induce actual linear equivalences on inverse limits, then on their
scalar extensions, respecting the actions and products they intertwine
at the finite levels.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open EtaleCohomology.Lefschetz
open scoped TensorProduct

namespace EtaleCohomology.Families

variable {ℓ : ℕ} [Fact ℓ.Prime] {T T' : Scheme.{u}} {i : ℕ}

section

variable (q : ∀ r, finiteLevelCohomology T ℓ r i ≃+ finiteLevelCohomology T' ℓ r i)
    (hq : ∀ r z, q r (finiteLevelReduction T ℓ r i z) =
      finiteLevelReduction T' ℓ r i (q (r + 1) z))

/-- Transport along compatible additive identifications of the finite
levels, including the torsion in the inverse limits. -/
def integralFibreEquiv : ellAdicCohomology T ℓ i ≃ₗ[ℤ_[ℓ]] ellAdicCohomology T' ℓ i where
  toFun x := ⟨fun r => q r (x.val r), fun r =>
    (hq r (x.val (r + 1))).symm.trans (congrArg (q r) (x.property r))⟩
  map_add' x y := ellAdicCohomology_ext T' ℓ i fun r => map_add (q r) (x.val r) (y.val r)
  map_smul' a x := ellAdicCohomology_ext T' ℓ i fun r =>
    map_smul_finiteLevelCohomology (q r).toAddMonoidHom a (x.val r)
  invFun y := ⟨fun r => (q r).symm (y.val r), fun r => by
    apply (q r).injective
    rw [hq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, y.property]⟩
  left_inv x := ellAdicCohomology_ext T ℓ i fun r => (q r).symm_apply_apply (x.val r)
  right_inv y := ellAdicCohomology_ext T' ℓ i fun r => (q r).apply_symm_apply (y.val r)

/-- Transport in rational cohomology. -/
def rationalFibreEquiv :
    rationalEllAdicCohomology ℓ T i ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ T' i :=
  (integralFibreEquiv q hq).baseChange ℤ_[ℓ] ℚ_[ℓ]
    (ellAdicCohomology T ℓ i) (ellAdicCohomology T' ℓ i)

/-- A pure tensor is transported by its integral factor. -/
theorem rationalFibreEquiv_tmul (s : ℚ_[ℓ]) (x : ellAdicCohomology T ℓ i) :
    rationalFibreEquiv q hq (s ⊗ₜ[ℤ_[ℓ]] x) = s ⊗ₜ[ℤ_[ℓ]] integralFibreEquiv q hq x := rfl

variable {G H : Type*} [Group G] [Group H]
    (ρ : ∀ r, Representation ℤ_[ℓ] G (finiteLevelCohomology T ℓ r i))
    (hρ : ∀ r g x, ρ r g (finiteLevelReduction T ℓ r i x) =
      finiteLevelReduction T ℓ r i (ρ (r + 1) g x))
    (τ : ∀ r, Representation ℤ_[ℓ] H (finiteLevelCohomology T' ℓ r i))
    (hτ : ∀ r g x, τ r g (finiteLevelReduction T' ℓ r i x) =
      finiteLevelReduction T' ℓ r i (τ (r + 1) g x))

/-- Equivariance with respect to any two elements which act compatibly
at all levels, even when the two base groups are different. -/
theorem rationalFibreEquiv_action (g : G) (g' : H)
    (hg : ∀ r x, q r (ρ r g x) = τ r g' (q r x)) (x : rationalEllAdicCohomology ℓ T i) :
    rationalFibreEquiv q hq (scalarExtension ℚ_[ℓ] (integralMonodromy ρ hρ) g x) =
      scalarExtension ℚ_[ℓ] (integralMonodromy τ hτ) g' (rationalFibreEquiv q hq x) := by
  let L := (rationalFibreEquiv q hq).toLinearMap
  let u := scalarExtension ℚ_[ℓ] (integralMonodromy ρ hρ) g
  let v := scalarExtension ℚ_[ℓ] (integralMonodromy τ hτ) g'
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact ((L.comp u).map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans ((v.comp L).map_add x y).symm)
  | tmul s x =>
    have ht : integralFibreEquiv q hq (integralMonodromy ρ hρ g x) =
        integralMonodromy τ hτ g' (integralFibreEquiv q hq x) :=
      ellAdicCohomology_ext T' ℓ i fun r => hg r (x.val r)
    exact congrArg (fun y => s ⊗ₜ[ℤ_[ℓ]] y) ht

end

variable {X : Scheme.{u}} (e : T ⟶ X) (e' : T' ⟶ X) {j d : ℕ} (h : i + j = d)
    (q : ∀ a r, finiteLevelCohomology T ℓ r a ≃+ finiteLevelCohomology T' ℓ r a)
    (hq : ∀ a r z, q a r (finiteLevelReduction T ℓ r a z) =
      finiteLevelReduction T' ℓ r a (q a (r + 1) z))
    (hc : ∀ r z x, q d r (finiteLevelCup T ℓ r i j d h z
      (finiteLevelCohomologyPullback ℓ e r j x)) =
      finiteLevelCup T' ℓ r i j d h (q i r z) (finiteLevelCohomologyPullback ℓ e' r j x))

include hc

/-- The cup action of global classes on the integral groups is respected. -/
theorem integralFibreEquiv_cup (z : ellAdicCohomology T ℓ i) (x : ellAdicCohomology X ℓ j) :
    integralFibreEquiv (q d) (hq d) (ellAdicCup T ℓ i j d h z (ellAdicCohomologyPullback ℓ e j x)) =
      ellAdicCup T' ℓ i j d h (integralFibreEquiv (q i) (hq i) z)
        (ellAdicCohomologyPullback ℓ e' j x) :=
  ellAdicCohomology_ext T' ℓ d fun r => hc r (z.val r) (x.val r)

/-- The same is true for the action of rational cohomology. -/
theorem rationalFibreEquiv_cup (z : rationalEllAdicCohomology ℓ T i)
    (x : rationalEllAdicCohomology ℓ X j) :
    rationalFibreEquiv (q d) (hq d)
        (rationalEllAdicCup T ℓ i j d h z (rationalEllAdicCohomologyPullback ℓ e j x)) =
      rationalEllAdicCup T' ℓ i j d h (rationalFibreEquiv (q i) (hq i) z)
        (rationalEllAdicCohomologyPullback ℓ e' j x) := by
  let D := rationalEllAdicCup T ℓ i j d h
  let E := rationalEllAdicCup T' ℓ i j d h
  let u := (rationalFibreEquiv (q i) (hq i)).toLinearMap
  let v := (rationalFibreEquiv (q d) (hq d)).toLinearMap
  let f := rationalEllAdicCohomologyPullback ℓ e j
  let g := rationalEllAdicCohomologyPullback ℓ e' j
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    exact ((v.comp (D.flip (f x))).map_add z w).trans
      ((congrArg₂ (· + ·) hz hw).trans (((E.flip (g x)).comp u).map_add z w).symm)
  | tmul s z =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      let a := s ⊗ₜ[ℤ_[ℓ]] z
      exact ((v.comp ((D a).comp f)).map_add x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (((E (u a)).comp g).map_add x y).symm)
    | tmul t x =>
      rw [rationalEllAdicCohomologyPullback_tmul, rationalEllAdicCup_tmul,
        rationalFibreEquiv_tmul, rationalFibreEquiv_tmul, rationalEllAdicCohomologyPullback_tmul,
        rationalEllAdicCup_tmul, integralFibreEquiv_cup e e' h q hq hc]

end EtaleCohomology.Families
