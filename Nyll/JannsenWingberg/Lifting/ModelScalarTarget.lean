/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelScalarCoordinates
public import Nyll.JannsenWingberg.Tame.DegreeCover
public import Nyll.JannsenWingberg.Lifting.DirectMarkedScalarLift

/-! # The model scalar target over the original tame stage -/

public section

noncomputable section

namespace JannsenWingberg

/-- When the action is trivial on a projected tame kernel, the semidirect
kernel is the direct product of that kernel and the original wild group. -/
@[expose] def semidirectKernelEquiv {A S D : Type*} [Group A] [Group S] [Group D]
    (q : S →* D) (ρ : S →* MulAut A)
    (hρ : ∀ s, q s = 1 → ρ s = 1) :
    (q.comp (SemidirectProduct.rightHom : A ⋊[ρ] S →* S)).ker ≃* q.ker × A where
  toFun x := (⟨x.val.right, x.property⟩, x.val.left)
  invFun x := ⟨⟨x.2, x.1.val⟩, x.1.property⟩
  left_inv x := Subtype.ext (SemidirectProduct.ext rfl rfl)
  right_inv x := Prod.ext (Subtype.ext rfl) rfl
  map_mul' x y := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · change (x.val * y.val).left = x.val.left * y.val.left
      rw [SemidirectProduct.mul_left, hρ x.val.right x.property]
      rfl

end JannsenWingberg

namespace JannsenWingberg.Model

attribute [local instance] regularPrimeSquareModule

variable (p : ℕ) [Fact p.Prime]

local notation "R₂" => ZMod (p ^ 2)

variable {S Δ : Type*} [Group S] [Group Δ]

/-- The projection of the model scalar target to the original tame stage. -/
@[expose] def scalarRegularTargetProjection (q : S →* Δ) (β : Δ →* R₂ˣ) :
    ScalarRegularTarget p q β →* Δ := q.comp SemidirectProduct.rightHom

/-- The wild coefficient action is trivial on the kernel of the tame degree cover. -/
theorem scalarRegularMulAction_eq_one (q : S →* Δ) (β : Δ →* R₂ˣ) (s : S)
    (hs : q s = 1) : multiplicativeLinearAction (scalarRegularAction p q β) s = 1 := by
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  apply Prod.ext
  · change (β (q s) : R₂) * x.toAdd.1 = x.toAdd.1
    rw [hs, map_one, Units.val_one, one_mul]
  · funext i
    change x.toAdd.2 (i * q s) = x.toAdd.2 i
    rw [hs, mul_one]

/-- The kernel over the original tame stage has the actual unramified and wild
coordinates, with the direct product group law. -/
@[expose] def scalarRegularKernelEquiv (q : S →* Δ) (β : Δ →* R₂ˣ) :
    (scalarRegularTargetProjection p q β).ker ≃*
      q.ker × Multiplicative (ScalarRegularCoefficients p Δ) :=
  semidirectKernelEquiv q (multiplicativeLinearAction (scalarRegularAction p q β))
    (scalarRegularMulAction_eq_one p q β)

/-- Conjugation by an actual tame lift acts on the kernel coordinates by tame
conjugation and by the specified linear action. -/
theorem scalarRegularKernelEquiv_tame_conj (q : S →* Δ) (β : Δ →* R₂ˣ) (t : S)
    (x : (scalarRegularTargetProjection p q β).ker) :
    scalarRegularKernelEquiv p q β (MulAut.conjNormal (SemidirectProduct.inr t) x) =
      (MulAut.conjNormal t (scalarRegularKernelEquiv p q β x).1,
        multiplicativeLinearAction (scalarRegularAction p q β) t
          (scalarRegularKernelEquiv p q β x).2) := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · change ((SemidirectProduct.inr t : ScalarRegularTarget p q β) * x.val *
      (SemidirectProduct.inr t)⁻¹).left =
        multiplicativeLinearAction (scalarRegularAction p q β) t x.val.left
    rw [← map_inv]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.right_inr,
      SemidirectProduct.left_inr, map_one, one_mul, mul_one]

omit [Fact p.Prime] in
/-- The unramified kernel of the degree cover is central in the whole tame cover. -/
theorem degreeCoverKernel_commute [TopologicalSpace Δ] {n : ℕ}
    (κ : TamePresentation.Carrier p →ₜ* Δ) (hn : 0 < n)
    (a : (TamePresentation.degreeCoverProjection κ hn).toMonoidHom.ker)
    (s : TamePresentation.DegreeCover κ hn) : Commute a.val s := by
  change a.val * s = s * a.val
  apply Subtype.ext
  apply Prod.ext
  · change a.val.val.1 * s.val.1 = s.val.1 * a.val.val.1
    have ha : a.val.val.1 = 1 := a.property
    rw [ha, one_mul, mul_one]
  · exact mul_comm _ _

/-- An old tame quotient with Frobenius period `f` yields the explicit finite
model scalar quotient, with the order-`p²` unramified line marked by `σ^f`. -/
theorem exists_modelScalarTarget (hp : 2 < p) (h : ℤ_[p]ˣ)
    [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier p →ₜ* Δ) (hκ : Function.Surjective κ)
    (β : Δ →* R₂ˣ) (a : R₂ˣ)
    (f e : ℕ) (hf : 0 < f) (he : 0 < e) (hpe : ¬ p ∣ e)
    (hfσ : κ (TamePresentation.sigma p) ^ f = 1)
    (hDegree : ∀ t, κ t = 1 → ∃ v : ClassFormation.ZHat,
      ClassFormation.zHatMulNat f v = (TamePresentation.degree p t).toAdd)
    (heτ : κ (TamePresentation.tau p) ^ e = 1) (heχ : h ^ e = 1)
    (hm : h ^ (p - 1) = 1)
    (hσ : β (κ (TamePresentation.sigma p)) = 1)
    (hτ : β (κ (TamePresentation.tau p)) = Units.map (PadicInt.toZModPow 2).toMonoidHom h) :
    let hn := Nat.mul_pos hf (pow_pos (Fact.out : p.Prime).pos 2)
    let η := TamePresentation.degreeCoverMap κ hn
    let q := (TamePresentation.degreeCoverProjection κ hn).toMonoidHom
    let E := ScalarRegularTarget p q β
    letI : TopologicalSpace E := ⊥
    ∃ (Φ : Carrier p h →ₜ* E)
      (c : q.ker) (eC : Multiplicative R₂ ≃* q.ker),
      Function.Surjective Φ ∧
      (∀ x, scalarRegularTargetProjection p q β (Φ x) = κ (tameProjection p h x)) ∧
      (∀ t, Φ (tameSection p h t) = SemidirectProduct.inr (η t)) ∧
      Φ (generator p h .wildZero) = SemidirectProduct.inl (Multiplicative.ofAdd ((a : R₂), 0)) ∧
      Φ (generator p h .wildOne) =
        SemidirectProduct.inl (Multiplicative.ofAdd (regularVector p (1 : Δ))) ∧
      c.val = η (TamePresentation.sigma p) ^ f ∧ eC (Multiplicative.ofAdd 1) = c ∧
      Φ (tameSection p h (TamePresentation.sigma p ^ f)) = SemidirectProduct.inr c.val := by
  let hp₂ : 0 < p ^ 2 := pow_pos (Fact.out : p.Prime).pos 2
  let hn := Nat.mul_pos hf hp₂
  let η := TamePresentation.degreeCoverMap κ hn
  let q := (TamePresentation.degreeCoverProjection κ hn).toMonoidHom
  let S := TamePresentation.DegreeCover κ hn
  let : NeZero (f * p ^ 2) := ⟨hn.ne'⟩
  let : Finite S := inferInstanceAs (Finite ↥(TamePresentation.DegreeCover κ hn))
  let : DiscreteTopology S :=
    inferInstanceAs (DiscreteTopology ↥(TamePresentation.DegreeCover κ hn))
  let : TopologicalSpace (ScalarRegularTarget p q β) := ⊥
  have hη : Function.Surjective η := TamePresentation.degreeCoverMap_surjective κ hn
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨t, ht⟩ := hκ x
    exact ⟨η t, ht⟩
  have hητ : η (TamePresentation.tau p) ^ e = 1 :=
    TamePresentation.degreeCoverMap_tau_pow_eq_one κ hn heτ
  obtain ⟨Φ, hSurj, hSec, hZero, hOne, hRight⟩ :=
    exists_surjective_scalarRegularTarget p hp h η hη q hq β a e he hpe hητ heχ hm hσ hτ
  obtain ⟨c, eC, hc, heC⟩ := TamePresentation.exists_degreeCover_kernel_equiv κ hf hp₂ hfσ hDegree
  refine ⟨Φ, c, eC, hSurj, ?_, hSec, hZero, hOne, hc, heC, ?_⟩
  · intro x
    change q (Φ x).right = κ (tameProjection p h x)
    exact congrArg q (hRight x)
  · rw [hSec, map_pow, hc]

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups

/-- The complete model maps onto the finite scalar and regular semidirect target
with the actual degree cover. This preserves the full original tame projection,
its section, every wild generator, and the marked Frobenius power. -/
theorem exists_modelScalarTarget
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (hκ : Function.Surjective κ)
    (χ : Δ →* (ZMod (p ^ depth))ˣ) (χk : Δ →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ depth)) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ depth)) ^ j)
    (hχkσ : (χk (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχkτ : χk (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβk : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χk (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j)
    (M : ℕ) (hM : 0 < M)
    (hMσ : κ (TamePresentation.sigma (p ^ f)) ^ M = 1)
    (hDegree : ∀ t, κ t = 1 → ∃ v : ClassFormation.ZHat,
      ClassFormation.zHatMulNat M v = (TamePresentation.degree (p ^ f) t).toAdd) :
    let : DecidableEq (Fin n × Δ) := Classical.typeDecidableEq _
    let R := ZMod (p ^ depth)
    let Rk := ZMod (p ^ k)
    let B := Rk × ((Fin n × Δ) → R)
    let hn := Nat.mul_pos hM (pow_pos (Fact.out : p.Prime).pos k)
    let S := TamePresentation.DegreeCover κ hn
    let q := (TamePresentation.degreeCoverProjection κ hn).toMonoidHom
    let η := TamePresentation.degreeCoverMap κ hn
    ∃ ρ : S →* MulAut (Multiplicative B),
      (∀ (t : S) (z : Multiplicative B),
        (ρ t z).toAdd = ((χk (q t) : Rk) * z.toAdd.1,
          fun j : Fin n × Δ => z.toAdd.2 (j.1, j.2 * q t))) ∧
      (∀ t, q t = 1 → ρ t = 1) ∧
      let E := Multiplicative B ⋊[ρ] S
      let : TopologicalSpace E := ⊥
      ∃ (Φ : Carrier p f n depth g β a b →ₜ* E)
        (c : q.ker) (eC : Multiplicative Rk ≃* q.ker),
        Function.Surjective Φ ∧
        (∀ z, q (Φ z).right = κ (tameProjection p f n depth g β a b hf z)) ∧
        (∀ t, Φ (tameSection p f n depth g β a b t) = SemidirectProduct.inr (η t)) ∧
        Φ (generator p f n depth g β a b (.inr 0)) =
          SemidirectProduct.inl (Multiplicative.ofAdd ((1 : Rk), 0)) ∧
        (∀ i : Fin n, Φ (generator p f n depth g β a b (.inr i.succ)) =
          SemidirectProduct.inl (Multiplicative.ofAdd ((0 : Rk), Pi.single (i, 1) 1))) ∧
        c.val = η (TamePresentation.sigma (p ^ f)) ^ M ∧
        eC (Multiplicative.ofAdd 1) = c ∧
        Φ (tameSection p f n depth g β a b (TamePresentation.sigma (p ^ f) ^ M)) =
          SemidirectProduct.inr c.val := by
  classical
  intro instDecidable R Rk B hn S q η
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let : NeZero (M * p ^ k) := ⟨hn.ne'⟩
  let : Finite S := inferInstanceAs (Finite (TamePresentation.DegreeCover κ hn))
  let : DiscreteTopology S :=
    inferInstanceAs (DiscreteTopology (TamePresentation.DegreeCover κ hn))
  let ρ : S →* MulAut (Multiplicative B) :=
    { toFun := fun t => AddEquiv.toMultiplicative
        ((LinearEquiv.smulOfUnit (M := Rk) (χk (q t))).toAddEquiv.prodCongr
          (LinearEquiv.funCongrLeft R R
            (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.mulRight (q t)))).toAddEquiv)
      map_one' := by
        apply MulEquiv.ext
        intro z
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change (χk (q 1) : Rk) * z.toAdd.1 = z.toAdd.1
          rw [map_one, map_one, Units.val_one, one_mul]
        · funext j
          change z.toAdd.2 (j.1, j.2 * q 1) = z.toAdd.2 j
          rw [map_one, mul_one]
      map_mul' t v := by
        apply MulEquiv.ext
        intro z
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change (χk (q (t * v)) : Rk) * z.toAdd.1 =
            (χk (q t) : Rk) * ((χk (q v) : Rk) * z.toAdd.1)
          rw [map_mul, map_mul, Units.val_mul, mul_assoc]
        · funext j
          change z.toAdd.2 (j.1, j.2 * q (t * v)) =
            z.toAdd.2 (j.1, (j.2 * q t) * q v)
          rw [map_mul, mul_assoc] }
  have hρ (t : S) (z : Multiplicative B) :
      (ρ t z).toAdd = ((χk (q t) : Rk) * z.toAdd.1,
        fun j : Fin n × Δ => z.toAdd.2 (j.1, j.2 * q t)) := rfl
  have hρker (t : S) (ht : q t = 1) : ρ t = 1 := by
    apply MulEquiv.ext
    intro z
    apply Multiplicative.toAdd.injective
    change (ρ t z).toAdd = z.toAdd
    rw [hρ, ht, map_one, Units.val_one, one_mul]
    apply Prod.ext
    · rfl
    · funext j
      change z.toAdd.2 (j.1, j.2 * 1) = z.toAdd.2 j
      rw [mul_one]
  refine ⟨ρ, hρ, hρker, ?_⟩
  intro E instTopology
  let : DiscreteTopology E := ⟨rfl⟩
  let π := tameProjection p f n depth g β a b hf
  let s := tameSection p f n depth g β a b
  let P := π.toMonoidHom.ker
  have hs : π.comp s = ContinuousMonoidHom.id _ :=
    tameProjection_comp_tameSection p f n depth g β a b hf
  have hs' (t : TamePresentation.Carrier (p ^ f)) : π (s t) = t :=
    DFunLike.congr_fun hs t
  obtain ⟨u, x, hu, hx, h0, hRegular, hCov⟩ :=
    exists_surjective_scalarRegularWildCoordinates p hp f n depth k hf g β a b
      κ hκ χ χk hχσ hχτ hβ hχkσ hχkτ hβk
  let inl : Multiplicative B →ₜ* E :=
    ⟨SemidirectProduct.inl, continuous_of_discreteTopology⟩
  let inr : S →ₜ* E := ⟨SemidirectProduct.inr, continuous_of_discreteTopology⟩
  have hEquiv (t : TamePresentation.Carrier (p ^ f)) (y : P) :
      (inl.comp u) (MulAut.conjNormal (s t) y) =
        MulAut.conj ((inr.comp η) t) ((inl.comp u) y) := by
    change (SemidirectProduct.inl (u (MulAut.conjNormal (s t) y)) : E) =
      SemidirectProduct.inr (η t) * SemidirectProduct.inl (u y) *
        (SemidirectProduct.inr (η t))⁻¹
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg (SemidirectProduct.inl : Multiplicative B →* E)
    apply Multiplicative.toAdd.injective
    rw [hρ]
    apply Prod.ext
    · exact (hCov t y).1
    · funext j
      exact (hCov t y).2 j
  obtain ⟨Φ, hΦP, hΦs⟩ := exists_continuousHom_of_splitKernel π s hs
    (inl.comp u) (inr.comp η) hEquiv
  obtain ⟨c, eC, hc, heC⟩ := TamePresentation.exists_degreeCover_kernel_equiv
    κ hM (pow_pos (Fact.out : p.Prime).pos k) hMσ hDegree
  have hWild (i : Fin (n + 1)) : Φ (generator p f n depth g β a b (.inr i)) = inl (u (x i)) :=
    (congrArg Φ (hx i)).symm.trans (hΦP (x i))
  refine ⟨Φ, c, eC, ?_, ?_, hΦs, ?_, ?_, hc, heC, ?_⟩
  · intro z
    obtain ⟨y, hy⟩ := hu z.left
    obtain ⟨t, ht⟩ := TamePresentation.degreeCoverMap_surjective κ hn z.right
    refine ⟨y.val * s t, ?_⟩
    rw [map_mul, hΦP, hΦs]
    change SemidirectProduct.inl (u y) * SemidirectProduct.inr (η t) = z
    rw [hy, ht, SemidirectProduct.inl_left_mul_inr_right]
  · intro z
    let y : P := ⟨z * (s (π z))⁻¹, by
      change π (z * (s (π z))⁻¹) = 1
      rw [map_mul, map_inv, hs', mul_inv_cancel]⟩
    have hy : y.val * s (π z) = z := inv_mul_cancel_right z _
    have hFormula : Φ z = inl (u y) * inr (η (π z)) :=
      (congrArg Φ hy).symm.trans ((map_mul Φ y.val (s (π z))).trans
        (congrArg₂ (· * ·) (hΦP y) (hΦs (π z))))
    rw [hFormula]
    change q (1 * η (π z)) = κ (π z)
    rw [one_mul]
    rfl
  · exact (hWild 0).trans (congrArg (fun z : B => inl (Multiplicative.ofAdd z)) h0)
  · intro i
    exact (hWild i.succ).trans
      (congrArg (fun z : B => inl (Multiplicative.ofAdd z)) (hRegular i))
  · rw [hΦs]
    change SemidirectProduct.inr (η (TamePresentation.sigma (p ^ f) ^ M)) =
      SemidirectProduct.inr c.val
    rw [map_pow, hc]

end JannsenWingberg.FiniteExtensionModel
