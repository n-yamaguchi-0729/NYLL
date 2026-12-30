/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTateInjection
public import Nyll.JannsenWingberg.Arithmetic.TwoLayerDual
public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.AmbientWildLift
public import Nyll.JannsenWingberg.Lifting.WildQuotientMarking
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePerfectness
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField

/-! # The arithmetic two-step lift across consecutive wild layers -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ContinuousCohomology TopRep SchemeTheory
open ClassFieldTheory.Brauer LocalFieldTheory ArithmeticTame CyclotomicMarking LowerQCentral

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "primeSquare" =>
  (Subtype.mk (p ^ 2) (pow_pos (Nat.Prime.pos (Fact.out : p.Prime)) 2) : ℕ+)
local notation "primeSquare_ne_zero" =>
  (Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Nat.Prime.ne_zero (Fact.out : p.Prime))) :
    ((p ^ 2 : ℕ) : Kp) ≠ 0)

local instance twoStepGaloisIsTopologicalGroup : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp Kp Ωp))

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
variable (W : Subgroup H) [W.Normal] (j : ℕ)

local notation "S" => ambientTerm W p
local notation "π" k:arg => QuotientGroup.mk' (S k)

/-- A marked lift to one more wild layer extends to a surjective two-step lift with full
wild image, by degree-two local Tate duality on the intervening finite coefficients. -/
theorem exists_padic_twoStep_lift (hp : Odd p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (hW : IsPGroup p W) (hj : 1 ≤ j)
    (r : Gp →ₜ* H ⧸ S j) (hr : Function.Surjective r)
    (hWild : (padicWildSubgroup p Q).map r.toMonoidHom = W.map (π j))
    (hLift : ∃ r' : Gp →ₜ* H ⧸ S (j + 1), (ambientTransition W p (Nat.le_succ j)).comp r' = r) :
    ∃ r'' : Gp →ₜ* H ⧸ S (j + 2), (ambientTransition W p (Nat.le_add_right j 2)).comp r'' = r ∧
      Function.Surjective r'' ∧
      (padicWildSubgroup p Q).map r''.toMonoidHom = W.map (π (j + 2)) := by
  let qB := ambientTransition W p (Nat.le_add_right j 2)
  let qA := ambientTransition W p (Nat.le_succ j)
  let k := ambientTransition W p (Nat.le_succ (j + 1))
  let : DiscreteTopology (H ⧸ S j) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology (H ⧸ S (j + 1)) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology (H ⧸ S (j + 2)) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : IsMulCommutative qB.toMonoidHom.ker :=
    ambientTransitionKer_isMulCommutative W p hj (Nat.le_add_right j 2) le_rfl
  let : IsMulCommutative qA.toMonoidHom.ker :=
    ambientTransitionKer_isMulCommutative W p hj (Nat.le_succ j) (Nat.le_succ (j + 1))
  obtain ⟨sB, hsB⟩ :=
    (ambientTransition_surjective W p (Nat.le_add_right j 2)).hasRightInverse
  have hk (y : H ⧸ S (j + 2)) : qA (k y) = qB y :=
    DFunLike.congr_fun (ambientTransition_comp W p (Nat.le_succ j) (Nat.le_succ (j + 1))) y
  let sA := k ∘ sB
  have hsA (x : H ⧸ S j) : qA (sA x) = x := (hk (sB x)).trans (hsB x)
  let X := AbelianExtension.coefficient qB sB hsB
  let Y := AbelianExtension.coefficient qA sA hsA
  let B := TopRep.res r.toMonoidHom X
  let A := TopRep.res r.toMonoidHom Y
  let q₀ : X ⟶ Y := AbelianExtension.coefficientMap qB sB hsB qA sA hsA k hk (fun _ => rfl)
  let q : B ⟶ A := (TopRep.resFunctor r.toMonoidHom).map q₀
  let eB : Additive (TwoLayers (G := W) p j) ≃+ B :=
    (ambientTransitionKerEquiv W p (Nat.le_add_right j 2)).toAdditive
  let eA : Additive (Layer (G := W) p j) ≃+ A :=
    (ambientTransitionKerEquiv W p (Nat.le_succ j)).toAdditive
  have hq (x : term (G := W) p j) :
      q (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eA (Additive.ofMul (QuotientGroup.mk' _ x)) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (q₀ (eB (Additive.ofMul (QuotientGroup.mk' _ x)))).toMul.val = _
    refine (AbelianExtension.coefficientMap_apply_val qB sB hsB qA sA hsA k hk (fun _ => rfl)
      (eB (Additive.ofMul (QuotientGroup.mk' _ x)))).trans ?_
    change k ((ambientTransitionKerEquiv W p (Nat.le_add_right j 2) (QuotientGroup.mk' _ x)).val) =
      (ambientTransitionKerEquiv W p (Nat.le_succ j) (QuotientGroup.mk' _ x)).val
    rw [ambientTransitionKerEquiv_mk, ambientTransitionKerEquiv_mk, ambientTransition_mk]
  let P := padicWildSubgroup p Q
  let ψ := wildQuotientMarking P W p r.toMonoidHom hWild hj
  have hψ := wildQuotientMarking_surjective P W p r.toMonoidHom hWild hj
  have hAction (g : P) (w : W) (hgw : r g.val = (π j) (w : H))
      (x : term (G := W) p j) :
      B.ρ g.val (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eB (Additive.ofMul (QuotientGroup.mk' _ (MulAut.conjNormal w x))) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    have hEval := AbelianExtension.coefficient_action qB sB hsB ((π (j + 2)) (w : H))
      (eB (Additive.ofMul (QuotientGroup.mk' _ x)))
    have hevalQ : qB ((π (j + 2)) (w : H)) = r g.val :=
      (ambientTransition_mk W p (Nat.le_add_right j 2) (w : H)).trans hgw.symm
    have hConj := (congrArg (fun z => X.ρ z (eB (Additive.ofMul (QuotientGroup.mk' _ x))))
      hevalQ).symm.trans hEval
    refine (congrArg (fun y : X => y.toMul.val) hConj).trans ?_
    change (π (j + 2)) (w : H) *
      (ambientTransitionKerEquiv W p (Nat.le_add_right j 2) (QuotientGroup.mk' _ x)).val *
      ((π (j + 2)) (w : H))⁻¹ =
        (ambientTransitionKerEquiv W p (Nat.le_add_right j 2)
          (QuotientGroup.mk' _ (MulAut.conjNormal w x))).val
    rw [ambientTransitionKerEquiv_mk, ambientTransitionKerEquiv_mk, ← map_inv, ← map_mul, ← map_mul]
    rfl
  let : NeZero ((p ^ 2 : ℕ) : Ωp) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ωp (p ^ 2)
  have hDual := surjective_padicTwoLayerDualPullback_invariants Q hp hj hζ ψ hψ q eA eB hq (by
    intro g c hc x
    have hg : r g.val ∈ W.map (π j) := hWild ▸ ⟨g.val, g.property, rfl⟩
    obtain ⟨w, hw, hgw⟩ := hg
    let v : W := ⟨w, hw⟩
    have hv := wildQuotientMarking_apply_of_eq P W p r.toMonoidHom hWild hj g v hgw.symm
    rw [hAction g v hgw.symm x]
    exact congrArg (fun y => eB (Additive.ofMul y))
      (twoLayers_conj_mk_eq_of_same_quotient p j (hv.symm.trans hc) x))
  let : Finite B := inferInstanceAs (Finite (Additive qB.toMonoidHom.ker))
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology (Additive qB.toMonoidHom.ker))
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology (Additive qA.toMonoidHom.ker))
  have hContinuous : Continuous (fun ga : Gp × B => B.ρ ga.1 ga.2) :=
    AbelianExtension.coefficient_action_continuous qB sB hsB r
  have hExponent (x : B) : p ^ 2 • x = 0 :=
    Additive.toMul.injective (ambientTransitionKer_pow_sq W p (Nat.le_add_right j 2) le_rfl x.toMul)
  have hPerfect := localTatePairingAdjoints_bijective Kp primeSquare B primeSquare_ne_zero
    hContinuous hExponent
  have hInject := h2_map_injective_of_invariantDual_surjective Kp primeSquare q primeSquare_ne_zero
    hPerfect.2.2.injective hDual
  obtain ⟨r'', hr''⟩ := AbelianExtension.exists_lift_of_lower_lift_of_h2_injective
    qB sB hsB r qA sA hsA k hk (fun _ => rfl) hLift hInject
  refine ⟨r'', hr'', ?_⟩
  exact surjective_and_wildImage_of_ambient_lift W hW dvd_rfl hj (Nat.le_add_right j 2) P
    r r'' hr hr'' hWild

end JannsenWingberg.Arithmetic
