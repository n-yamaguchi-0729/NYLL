/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.TameCupLift

/-!
# Evaluation of the determinant lift on the relative tame preimage
-/

@[expose] public section

open ProCGroups.WreathProducts

namespace JannsenWingberg

/-- Conjugation of a central determinant profile translates its tame index.
The identity holds over every commutative coefficient ring and for every
choice of the determinant parameter. -/
theorem wreath_conj_central (T Δ : Type*) [Group T] [MulAction T Δ]
    {R : Type*} [CommRing R] {half : R}
    (w : PermutationalWreathProduct (Heisenberg half) Δ T) (a : Δ → R) :
    w * SemidirectProduct.inl (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (a z))) *
        w⁻¹ =
      SemidirectProduct.inl (fun z =>
        Heisenberg.centralInclusion (Multiplicative.ofAdd (a (w.right⁻¹ • z)))) := by
  apply SemidirectProduct.ext
  · funext z
    rw [permutationalWreathProduct_mul_left_apply, permutationalWreathProduct_mul_left_apply,
      permutationalWreathProduct_inv_left_apply, SemidirectProduct.mul_right,
      SemidirectProduct.right_inl, mul_one, ← mul_smul, mul_inv_cancel, one_smul]
    let C : Heisenberg half := ⟨0, 0, a (w.right⁻¹ • z)⟩
    change w.left z * C * (w.left z)⁻¹ = C
    have hswap : w.left z * C = C * w.left z := by
      apply Heisenberg.ext
      · change (w.left z).first + 0 = 0 + (w.left z).first
        rw [add_zero, zero_add]
      · change (w.left z).second + 0 = 0 + (w.left z).second
        rw [add_zero, zero_add]
      · change (w.left z).central + C.central +
            half * ((w.left z).first * 0 - (w.left z).second * 0) =
          C.central + (w.left z).central +
            half * (0 * (w.left z).second - 0 * (w.left z).first)
        ring
    rw [hswap, mul_assoc, mul_inv_cancel, mul_one]
  · change (w.right * 1) * w.right⁻¹ = 1
    rw [mul_one, mul_inv_cancel]

namespace Model

open ProCGroups.Presentations

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {T Δ : Type*} [Group T] [Group Δ] [MulAction T Δ]
variable [TopologicalSpace T]
variable {R : Type*} [CommRing R] {half : R}
variable [TopologicalSpace (Heisenberg half)]

local notation "W[" half ", " Δ ", " T "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable [TopologicalSpace W[half, Δ, T]] [DiscreteTopology W[half, Δ, T]]

/-- Evaluation at the identity on the inverse image of the marked open tame preimage.
The right coordinate of an element in this subgroup fixes the identity of the tame quotient. -/
def relativeTamePreimageEvaluation
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (θ : RelativeFree p →ₜ* W[half, Δ, T])
    (hproj : ∀ x, (θ x).right = q (tameProjection p h (fromRelativeFree p h x))) :
    ((κ.comp q.toMonoidHom).comp ((tameProjection p h).comp
      (fromRelativeFree p h)).toMonoidHom).ker →ₜ* Heisenberg half where
  toFun x := (θ x.val).left 1
  map_one' := by
    change (θ 1).left 1 = 1
    rw [map_one]
    rfl
  map_mul' x y := by
    have hx : κ (θ x.val).right = 1 := by
      rw [hproj]
      exact MonoidHom.mem_ker.mp x.property
    change (θ (x.val * y.val)).left 1 = (θ x.val).left 1 * (θ y.val).left 1
    rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hx, mul_one]
  continuous_toFun :=
    (continuous_of_discreteTopology (f := fun w : W[half, Δ, T] => w.left 1)).comp
      (θ.continuous_toFun.comp continuous_subtypeVal)

/-- Evaluation on the marked relative preimage is the left coordinate at the identity. -/
@[simp] theorem relativeTamePreimageEvaluation_apply
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (θ : RelativeFree p →ₜ* W[half, Δ, T])
    (hproj : ∀ x, (θ x).right = q (tameProjection p h (fromRelativeFree p h x)))
    (x : ((κ.comp q.toMonoidHom).comp ((tameProjection p h).comp
      (fromRelativeFree p h)).toMonoidHom).ker) :
    relativeTamePreimageEvaluation p h q κ hTranslate θ hproj x = (θ x.val).left 1 := rfl

/-- The central coordinate at a tame index is the value of the evaluation lift on the
corresponding conjugate of the relative wild relator. -/
theorem relativeTamePreimageEvaluation_conj_relator
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (θ : RelativeFree p →ₜ* W[half, Δ, T])
    (hproj : ∀ x, (θ x).right = q (tameProjection p h (fromRelativeFree p h x)))
    (a : Δ → R) (s : RelativeFree p)
    (hθ : θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
      SemidirectProduct.inl (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (a z)))) :
    let r : RelativeFree p := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
    ∃ x : ((κ.comp q.toMonoidHom).comp ((tameProjection p h).comp
        (fromRelativeFree p h)).toMonoidHom).ker,
      x.val = s * r * s⁻¹ ∧ relativeTamePreimageEvaluation p h q κ hTranslate θ hproj x =
        Heisenberg.centralInclusion (Multiplicative.ofAdd
          (a (κ (q (tameProjection p h (fromRelativeFree p h s)))))) := by
  let r : RelativeFree p := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
  have hr : fromRelativeFree p h r = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [fromRelativeFree_ker]
    exact subset_closedNormalClosure _ (Set.mem_singleton _)
  let x : ((κ.comp q.toMonoidHom).comp ((tameProjection p h).comp
      (fromRelativeFree p h)).toMonoidHom).ker :=
    ⟨s * r * s⁻¹, MonoidHom.mem_ker.mpr (by
      change κ (q (tameProjection p h (fromRelativeFree p h (s * r * s⁻¹)))) = 1
      simp only [map_mul, map_inv, hr, mul_one, mul_inv_cancel, map_one])⟩
  refine ⟨x, rfl, ?_⟩
  change (θ (s * r * s⁻¹)).left 1 = _
  rw [map_mul, map_mul, map_inv, hθ, wreath_conj_central]
  change Heisenberg.centralInclusion
    (Multiplicative.ofAdd (a ((θ s).right⁻¹ • (1 : Δ)))) = _
  rw [hTranslate, one_mul, hproj]

variable [DiscreteTopology T]

omit [Group Δ] in
/-- In the relative determinant lift, the first face is the carry of the tame degree
at every coordinate. The relative wild generators have zero first face. -/
theorem relativeLift_first_eq_unramifiedCarry
    {Q f : ℕ} [NeZero (f * Q)] {half : ZMod Q}
    [TopologicalSpace W[half, Δ, T]] [DiscreteTopology W[half, Δ, T]]
    (q : TamePresentation.Carrier p →ₜ* T)
    (d : T →* Multiplicative (ZMod (f * Q))) (i : Δ → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f Q (d t).toAdd (i z))
    (θ : RelativeFree p →ₜ* W[half, Δ, T])
    (htame : θ.comp (relativeTameSection p) = (unramifiedCarryWreathSection d i hi).comp q)
    (a₀ a₁ : Δ → Heisenberg half)
    (hzero : θ (relativeGenerator p .wildZero) = SemidirectProduct.inl a₀)
    (hone : θ (relativeGenerator p .wildOne) = SemidirectProduct.inl a₁)
    (ha₀ : ∀ z, (a₀ z).first = 0) (ha₁ : ∀ z, (a₁ z).first = 0)
    (x : RelativeFree p) (z : Δ) :
    ((θ x).left z).first =
      unramifiedCarry f Q (d (q (tameProjection p h (fromRelativeFree p h x)))).toAdd (i z) := by
  let E := PermutationalWreathProduct (Multiplicative (ZMod Q)) Δ T
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let first : Heisenberg half →* Multiplicative (ZMod Q) :=
    { toFun := fun w => Multiplicative.ofAdd w.first
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F : W[half, Δ, T] →ₜ* E :=
    ⟨permutationalWreathProductMapLeft first, continuous_of_discreteTopology⟩
  let t := (tameProjection p h).comp (fromRelativeFree p h)
  let s : T →ₜ* W[half, Δ, T] := unramifiedCarryWreathSection d i hi
  have heq : F.comp θ = F.comp (s.comp (q.comp t)) := by
    apply relativeHom_ext p
    intro j
    change F (θ (relativeGenerator p j)) =
      F (s (q (tameProjection p h (generator p h j))))
    cases j
    · rw [tameProjection_frobenius, ← relativeTameSection_sigma]
      apply congrArg F
      exact DFunLike.congr_fun htame (TamePresentation.sigma p)
    · rw [tameProjection_inertia, ← relativeTameSection_tau]
      apply congrArg F
      exact DFunLike.congr_fun htame (TamePresentation.tau p)
    · rw [tameProjection_wildZero, map_one q, map_one s, map_one F, hzero]
      apply SemidirectProduct.ext
      · funext u
        change Multiplicative.ofAdd (a₀ u).first = 1
        rw [ha₀]
        rfl
      · rfl
    · rw [tameProjection_wildOne, map_one q, map_one s, map_one F, hone]
      apply SemidirectProduct.ext
      · funext u
        change Multiplicative.ofAdd (a₁ u).first = 1
        rw [ha₁]
        rfl
      · rfl
  exact congrArg (fun w : E => (w.left z).toAdd) (DFunLike.congr_fun heq x)

/-- The carry at any index of the unramified power of degree `f * k` is `k`.
At degree `f` this gives the normalized unramified character value `1`. -/
theorem unramifiedCarry_natCast_mul (Q f k : ℕ) (i : Fin f) :
    unramifiedCarry f Q (↑(f * k) : ZMod (f * Q)) i = (k : ZMod Q) := by
  rw [unramifiedCarry, ZMod.val_natCast, cyclicCarry_mod_period, cyclicCarry_mul]

end Model

end JannsenWingberg
