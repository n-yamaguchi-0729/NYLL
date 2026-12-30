/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.JannsenWingberg.Cohomology.RelativeFreeRelatorRestrictionModP
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame
public import Nyll.JannsenWingberg.Lifting.SplitCharacters
import Nyll.JannsenWingberg.Lifting.DirectMarkedScalarLift

/-! # The weighted trace of an ambient relator restriction is zero -/

@[expose] public section

namespace JannsenWingberg.Model

open ProCGroups
open scoped BigOperators commutatorElement

private theorem trace_rightTranslation {R : Type*} {Δ : Type*} [CommRing R] [Group Δ] [Fintype Δ]
    (χ : Δ →* Rˣ) (t : Δ) (a : Δ → R) :
    modelCharacterTrace χ (fun δ => a (δ * t)) = (χ t : R) * modelCharacterTrace χ a := by
  change (∑ δ : Δ, (↑(χ δ)⁻¹ : R) * a (δ * t)) =
    (χ t : R) * ∑ δ : Δ, (↑(χ δ)⁻¹ : R) * a δ
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro δ
  change _ = (χ t : R) * ((↑(χ (δ * t))⁻¹ : R) * a (δ * t))
  rw [map_mul, mul_inv_rev, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

private theorem map_trace {R : Type*} {S : Type*} {Δ : Type*}
    [CommRing R] [CommRing S] [Group Δ] [Fintype Δ]
    (f : R →+* S) (χ : Δ →* Rˣ) (a : Δ → R) :
    f (modelCharacterTrace χ a) =
      modelCharacterTrace ((Units.map f.toMonoidHom).comp χ) (f ∘ a) := by
  change f (∑ t : Δ, (↑(χ t)⁻¹ : R) * a t) =
    ∑ t : Δ, (↑(((Units.map f.toMonoidHom).comp χ) t)⁻¹ : S) * (f ∘ a) t
  rw [map_sum]
  simp only [map_mul]
  rfl

/-- The original invariant character produces an actual scalar semidirect lift.
Its kernel value is the weighted trace of that same character on the section orbit. -/
private theorem exists_weightedTraceLift (Q : ℕ)
    {G T Δ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group T] [TopologicalSpace T] [Group Δ] [Fintype Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ]
    (π : G →ₜ* T) (s : T →ₜ* G) (hs : π.comp s = ContinuousMonoidHom.id T)
    (κ : T →ₜ* Δ) (u : Δ → T) (hu : Function.RightInverse u κ)
    (χR : Δ →* (ZMod Q)ˣ)
    (c : (κ.comp π).toMonoidHom.ker →ₜ* Multiplicative (ZMod Q)) :
    let P := π.toMonoidHom.ker
    let ρ : Δ →* ZMod Q ≃ₗ[ZMod Q] ZMod Q :=
      (Units.mulLeftLinearEquiv (ZMod Q) (ZMod Q)).comp χR
    let E := Multiplicative (ZMod Q) ⋊[multiplicativeLinearAction ρ] Δ
    letI : TopologicalSpace E := ⊥
    ∃ (φ : P →ₜ* Multiplicative (ZMod Q)) (F : G →ₜ* E),
      (∀ x : P, F x.val = SemidirectProduct.inl (φ x)) ∧
      (∀ t : T, F (s t) = SemidirectProduct.inr (κ t)) ∧
      ∀ (r : (κ.comp π).toMonoidHom.ker) (hr : π r.val = 1),
        (φ ⟨r.val, MonoidHom.mem_ker.mpr hr⟩).toAdd =
          modelCharacterTrace χR (fun δ => (c (MulAut.conjNormal (s (u δ)) r)).toAdd) := by
  intro P ρ E
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let U := (κ.comp π).toMonoidHom.ker
  let R := ZMod Q
  let A := Multiplicative R
  have hs_apply (t : T) : π (s t) = t := DFunLike.congr_fun hs t
  have hPU : P ≤ U := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change κ (π x) = 1
    rw [show π x = 1 from MonoidHom.mem_ker.mp hx, map_one]
  let i : P →ₜ* U := ⟨Subgroup.inclusion hPU, continuous_subtypeVal.subtype_mk _⟩
  let α : T →* MulAut P := (MulAut.conjNormal : _ →* MulAut P).comp s.toMonoidHom
  have hα (t : T) : Continuous (α t : P → P) :=
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv P (s t)).continuous_toFun
  have hInvariant (t : κ.toMonoidHom.ker) (x : P) :
      (c.comp i) (α t.val x) = (c.comp i) x := by
    let a : U := ⟨s t.val, MonoidHom.mem_ker.mpr (by
      change κ (π (s t.val)) = 1
      rw [hs_apply]
      exact MonoidHom.mem_ker.mp t.property)⟩
    have he : i (α t.val x) = a * i x * a⁻¹ := Subtype.ext rfl
    change c (i (α t.val x)) = c (i x)
    rw [he, map_mul, map_mul, map_inv, mul_comm (c a), mul_assoc, mul_inv_cancel, mul_one]
  let C : {ψ : P →ₜ* A // ∀ t : κ.toMonoidHom.ker, ∀ x : P, ψ (α t.val x) = ψ x} :=
    ⟨c.comp i, hInvariant⟩
  let ψ := invariantCharacterEquivRightTranslation (B := A) α hα κ.toMonoidHom hu.surjective C
  let ψA : P →ₜ* Multiplicative (Δ → R) := ψ.val
  let trace : Multiplicative (Δ → R) →ₜ* A :=
    ⟨AddMonoidHom.toMultiplicative (modelCharacterTrace χR).toAddMonoidHom,
      continuous_of_discreteTopology⟩
  let φ := trace.comp ψA
  have hAct (t : T) (x : P) :
      φ (α t x) = multiplicativeLinearAction ρ (κ t) (φ x) := by
    apply Multiplicative.toAdd.injective
    have he : (fun δ => (ψ.val (α t x) δ).toAdd) = fun δ => (ψ.val x (δ * κ t)).toAdd :=
      funext fun δ => congrArg Multiplicative.toAdd (ψ.property t x δ)
    change modelCharacterTrace χR (fun δ => (ψ.val (α t x) δ).toAdd) =
      (χR (κ t) : R) * modelCharacterTrace χR (fun δ => (ψ.val x δ).toAdd)
    rw [he]
    exact trace_rightTranslation χR (κ t) (fun δ => (ψ.val x δ).toAdd)
  let inlC : A →ₜ* E := ⟨SemidirectProduct.inl, continuous_of_discreteTopology⟩
  let inrC : Δ →ₜ* E := ⟨SemidirectProduct.inr, continuous_of_discreteTopology⟩
  obtain ⟨F, hFKer, hFSection⟩ := exists_continuousHom_of_splitKernel
    π s hs (inlC.comp φ) (inrC.comp κ) (by
      intro t x
      change SemidirectProduct.inl (φ (α t x)) =
        SemidirectProduct.inr (κ t) * SemidirectProduct.inl (φ x) *
          (SemidirectProduct.inr (κ t) : E)⁻¹
      rw [hAct, ← map_inv]
      exact SemidirectProduct.inl_aut (κ t) (φ x))
  refine ⟨φ, F, hFKer, hFSection, ?_⟩
  intro r hr
  let rP : P := ⟨r.val, MonoidHom.mem_ker.mpr hr⟩
  have hProfile : (fun δ => (ψ.val rP δ).toAdd) =
      fun δ => (c (MulAut.conjNormal (s (u δ)) r)).toAdd := by
    funext δ
    have hx := invariantCharacterEquivRightTranslation_apply α hα κ.toMonoidHom
      hu.surjective C (u δ) rP
    change ψ.val rP (κ (u δ)) = c (i (α (u δ) rP)) at hx
    rw [hu] at hx
    have hrEq : i (α (u δ) rP) = MulAut.conjNormal (s (u δ)) r :=
      Subtype.ext rfl
    exact congrArg Multiplicative.toAdd (hx.trans (congrArg c hrEq))
  change modelCharacterTrace χR (fun δ => (ψ.val rP δ).toAdd) = _
  rw [hProfile]

section CofinalTrace

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
local notation "R" => ZMod (p ^ 1)

private theorem cofinal_relator_trace_pow_one (hp : 2 < p)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (u : Δ → TamePresentation.Carrier p)
    (hu : Function.RightInverse u κ)
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let U := (κ.comp ((tameProjection p h).comp (fromRelativeFree p h))).toMonoidHom.ker
    let χR := (Units.map (PadicInt.toZModPow 1 (p := p)).toMonoidHom).comp χ
    ∀ (c : U →ₜ* Multiplicative R) (r : U),
      r.val = ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h) →
      modelCharacterTrace χR (fun δ =>
        (c (MulAut.conjNormal (relativeTameSection p (u δ)) r)).toAdd) = 0 := by
  intro U χR c r hr
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let T := TamePresentation.Carrier p
  let π := (tameProjection p h).comp (fromRelativeFree p h)
  let s := relativeTameSection p
  let P := π.toMonoidHom.ker
  let A := Multiplicative R
  let ρ : Δ →* R ≃ₗ[R] R := (Units.mulLeftLinearEquiv R R).comp χR
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  have hProjGen (i : Generator) : fromRelativeFree p h (relativeGenerator p i) = generator p h i :=
    fromRelativeFree_mk p h _
  have hs : π.comp s = ContinuousMonoidHom.id T := by
    apply TamePresentation.hom_ext
    · change tameProjection p h (fromRelativeFree p h (relativeTameSection p
        (TamePresentation.sigma p))) = TamePresentation.sigma p
      rw [relativeTameSection_sigma, hProjGen, tameProjection_frobenius]
    · change tameProjection p h (fromRelativeFree p h (relativeTameSection p
        (TamePresentation.tau p))) = TamePresentation.tau p
      rw [relativeTameSection_tau, hProjGen, tameProjection_inertia]
  obtain ⟨φ, F, hFKer, hFSection, hTrace⟩ :=
    exists_weightedTraceLift (p ^ 1) π s hs κ u hu χR c
  let x₀ : P := ⟨relativeGenerator p .wildZero, MonoidHom.mem_ker.mpr (by
    change tameProjection p h (fromRelativeFree p h (relativeGenerator p .wildZero)) = 1
    rw [hProjGen, tameProjection_wildZero])⟩
  let x₁ : P := ⟨relativeGenerator p .wildOne, MonoidHom.mem_ker.mpr (by
    change tameProjection p h (fromRelativeFree p h (relativeGenerator p .wildOne)) = 1
    rw [hProjGen, tameProjection_wildOne])⟩
  have hrP : r.val ∈ P := by
    have hrG : r.val ∈ (fromRelativeFree p h).toMonoidHom.ker := by
      rw [hr, fromRelativeFree_ker]
      exact ProCGroups.Presentations.subset_closedNormalClosure _ (Set.mem_singleton _)
    apply MonoidHom.mem_ker.mpr
    change tameProjection p h (fromRelativeFree p h r.val) = 1
    rw [show fromRelativeFree p h r.val = 1 from MonoidHom.mem_ker.mp hrG, map_one]
  let rP : P := ⟨r.val, hrP⟩
  let σ := κ (TamePresentation.sigma p)
  let τ := κ (TamePresentation.tau p)
  have ht : σ * τ * σ⁻¹ = τ ^ p := by
    change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have heh : h ^ orderOf τ = 1 := by
    rw [← hχτ]
    change χ τ ^ orderOf τ = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hσρ (a : R) : ρ σ a = a := by
    change PadicInt.toZModPow 1 (↑(χ σ) : ℤ_[p]) * a = a
    rw [show χ σ = 1 from hχσ, Units.val_one, map_one, one_mul]
  have hτρ (a : R) : ρ τ a = PadicInt.toZModPow 1 (↑h : ℤ_[p]) • a := by
    change PadicInt.toZModPow 1 (↑(χ τ) : ℤ_[p]) * a = _
    rw [show χ τ = h from hχτ]
    rfl
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : A →* E := SemidirectProduct.inl
  have hScalar (a b : R) : wildRelator p h (inr σ) (inr τ)
      (inl (Multiplicative.ofAdd a)) (inl (Multiplicative.ofAdd b)) = 1 := by
    let x := inl (Multiplicative.ofAdd a)
    let z := inl (Multiplicative.ofAdd b)
    let y := wildAuxiliary p h (inr σ) (inr τ) z
    let d : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
    have hy : y = inl y.left := by
      apply SemidirectProduct.ext (show y.left = (inl y.left).left from rfl)
      change d (wildAuxiliary p h (inr σ) (inr τ) z) = 1
      rw [map_wildAuxiliary]
      exact wildAuxiliary_one_of_tame_relation p hp h σ τ ht
    have hComm : ⁅z, y⁆ = 1 := by
      apply commutatorElement_eq_one_iff_commute.mpr
      rw [hy]
      exact (Commute.all (Multiplicative.ofAdd b) y.left).map inl
    rw [commutatorElement_def] at hComm
    have hpCast : (p : R) = 0 :=
      (congrArg (Nat.cast : ℕ → R) (pow_one p).symm).trans (ZMod.natCast_self (p ^ 1))
    have hPow : z ^ p = 1 := by
      change (inl (Multiplicative.ofAdd b)) ^ p = 1
      rw [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul R, hpCast, zero_smul,
        ofAdd_zero, map_one]
    have hConj : inr σ * x * (inr σ)⁻¹ = x := by
      rw [← map_inv, ← SemidirectProduct.inl_aut]
      exact congrArg (fun c : R => inl (Multiplicative.ofAdd c)) (hσρ a)
    let e := orderOf τ
    have hpe : ¬ p ∣ e := (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) ht).symm
    let red : ℤ_[p] →+* R := PadicInt.toZModPow 1
    let u := (isUnit_padic_natCast p e hpe).unit
    have hu : (↑u⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
      (congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (isUnit_padic_natCast p e hpe).unit_spec.symm).trans
        (Units.inv_mul u)
    have hk : red (↑u⁻¹ : ℤ_[p]) * (e : R) = 1 := by
      rw [← map_natCast red, ← map_mul, hu, map_one]
    have hbc : red (↑h⁻¹ : ℤ_[p]) * red (↑h : ℤ_[p]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hAngle : angleWord p h x (inr τ) = x := by
      have hEval := angleWord_eq_weightedInertiaAverage p 1 ρ h τ a e
        (orderOf_pos τ) hpe (pow_orderOf_eq_one τ) hh heh
      exact hEval.trans (congrArg (fun c : R => inl (Multiplicative.ofAdd c))
        (weightedInertiaAverage_eq_self ρ _ _ τ e _ a hbc hk (hτρ a)))
    change z * wildAuxiliary p h (inr σ) (inr τ) z * z⁻¹ *
      (wildAuxiliary p h (inr σ) (inr τ) z)⁻¹ = 1 at hComm
    change wildRelator p h (inr σ) (inr τ) x z = 1
    simp only [wildRelator, hConj, hAngle, hPow, hComm, mul_one, inv_mul_cancel]
  have hFr : F r.val = 1 := by
    rw [hr, freeWildRelator, map_wildRelator, map_wildRelator]
    change wildRelator p h (F (relativeGenerator p .frobenius))
      (F (relativeGenerator p .inertia)) (F x₀.val) (F x₁.val) = 1
    rw [← relativeTameSection_sigma p, ← relativeTameSection_tau p]
    change wildRelator p h (F (s (TamePresentation.sigma p)))
      (F (s (TamePresentation.tau p))) (F x₀.val) (F x₁.val) = 1
    rw [hFSection, hFSection, hFKer x₀, hFKer x₁]
    exact hScalar (φ x₀).toAdd (φ x₁).toAdd
  have hZero : φ rP = 1 := by
    have he := hFKer rP
    change F r.val = _ at he
    rw [hFr] at he
    exact congrArg SemidirectProduct.left he.symm
  have hTraceR := hTrace r (MonoidHom.mem_ker.mp hrP)
  change (φ rP).toAdd = _ at hTraceR
  rw [← hTraceR]
  exact congrArg Multiplicative.toAdd hZero

/-- The weighted trace vanishes on the restriction of every mod-`p` character of the
relative free inverse image to its marked relator orbit. -/
theorem cofinal_relator_restriction_trace_eq_zero (hp : 2 < p)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (u : Δ → TamePresentation.Carrier p)
    (hu : Function.RightInverse u κ)
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let U := (κ.comp ((tameProjection p h).comp (fromRelativeFree p h))).toMonoidHom.ker
    let χR := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp χ
    ∀ (c : U →ₜ* Multiplicative (ZMod p)) (r : U),
      r.val = ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h) →
      modelCharacterTrace χR (fun δ =>
        (c (MulAut.conjNormal (relativeTameSection p (u δ)) r)).toAdd) = 0 := by
  intro U χR c r hr
  let e := ZMod.ringEquivCongr (pow_one p)
  let eMul : Multiplicative (ZMod p) →ₜ* Multiplicative R :=
    ⟨(AddEquiv.toMultiplicative e.symm.toAddEquiv).toMonoidHom, continuous_of_discreteTopology⟩
  let χ₀ := (Units.map (PadicInt.toZModPow 1 (p := p)).toMonoidHom).comp χ
  have he := cofinal_relator_trace_pow_one p h hp κ u hu χ hχσ hχτ hh (eMul.comp c) r hr
  have hMap := congrArg e.toRingHom he
  change e.toRingHom (modelCharacterTrace χ₀ (fun δ => e.symm
    (c (MulAut.conjNormal (relativeTameSection p (u δ)) r)).toAdd)) = e.toRingHom 0 at hMap
  have hχ : (Units.map e.toRingHom.toMonoidHom).comp χ₀ = χR := by
    apply MonoidHom.ext
    intro t
    apply Units.ext
    exact padic_toZModPow_one_congr p (χ t)
  rw [map_trace, hχ, map_zero] at hMap
  let b (δ : Δ) := (c (MulAut.conjNormal (relativeTameSection p (u δ)) r)).toAdd
  have hCoeff : (⇑e.toRingHom ∘ fun δ => e.symm (b δ)) = b :=
    funext fun δ => e.apply_symm_apply (b δ)
  change modelCharacterTrace χR (⇑e.toRingHom ∘ fun δ => e.symm (b δ)) = 0 at hMap
  rw [hCoeff] at hMap
  exact hMap

end CofinalTrace

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations

/-- Every ambient integral character has zero weighted trace on the original
full relator orbit. The coefficient exponent is bounded by, and does not replace,
the depth appearing in the displayed relation. -/
theorem cofinal_relator_restriction_primePower_trace_eq_zero
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (hkd : k ≤ depth) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ)
    (u : Δ → TamePresentation.Carrier (p ^ f)) (hu : Function.RightInverse u κ)
    (χ : Δ →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j) :
    let q := fromRelativeFree p f n depth g β a b
    let π := (tameProjection p f n depth g β a b hf).comp q
    let U := (κ.comp π).toMonoidHom.ker
    ∀ (c : U →ₜ* Multiplicative (ZMod (p ^ k))) (r : U),
      r.val = relativeWildRelator p f n depth g β a b →
      modelCharacterTrace χ (fun δ =>
        (c (MulAut.conjNormal (relativeTameSection p f n (u δ)) r)).toAdd) = 0 := by
  intro q π U c r hr
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ k)
  let T := TamePresentation.Carrier (p ^ f)
  let s := relativeTameSection p f n
  let P := π.toMonoidHom.ker
  let A := Multiplicative R
  let ρ : Δ →* R ≃ₗ[R] R := (Units.mulLeftLinearEquiv R R).comp χ
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  have hProjGen (i : Generator n) :
      q (relativeGenerator p f n i) = generator p f n depth g β a b i :=
    fromRelativeFree_mk p f n depth g β a b _
  have hs : π.comp s = ContinuousMonoidHom.id T := by
    apply TamePresentation.hom_ext
    · change tameProjection p f n depth g β a b hf
        (q (relativeTameSection p f n (TamePresentation.sigma (p ^ f)))) = _
      rw [relativeTameSection_sigma, hProjGen, tameProjection_frobenius]
      rfl
    · change tameProjection p f n depth g β a b hf
        (q (relativeTameSection p f n (TamePresentation.tau (p ^ f)))) = _
      rw [relativeTameSection_tau, hProjGen, tameProjection_inertia]
      rfl
  obtain ⟨φ, F, hFKer, hFSection, hTrace⟩ :=
    Model.exists_weightedTraceLift (p ^ k) π s hs κ u hu χ c
  let x (i : ℕ) : P := ⟨wildSequence n (relativeGenerator p f n) i,
    MonoidHom.mem_ker.mpr (by
      change tameProjection p f n depth g β a b hf
        (q (wildSequence n (relativeGenerator p f n) i)) = 1
      unfold wildSequence
      split_ifs
      · rw [hProjGen, tameProjection_wild]
      · rw [map_one, map_one])⟩
  have hrP : r.val ∈ P := by
    have hrq : r.val ∈ q.toMonoidHom.ker := by
      rw [hr, fromRelativeFree_ker]
      exact subset_closedNormalClosure _ (Set.mem_singleton _)
    apply MonoidHom.mem_ker.mpr
    change tameProjection p f n depth g β a b hf (q r.val) = 1
    rw [show q r.val = 1 from MonoidHom.mem_ker.mp hrq, map_one]
  let σ := κ (TamePresentation.sigma (p ^ f))
  let τ := κ (TamePresentation.tau (p ^ f))
  have ht : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change κ (TamePresentation.sigma (p ^ f)) * κ (TamePresentation.tau (p ^ f)) *
      (κ (TamePresentation.sigma (p ^ f)))⁻¹ = κ (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hpe : ¬ p ∣ orderOf τ := by
    have hcop := orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) ht
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff hf _ p).mp hcop).symm
  let cτ : R := ↑((χ τ)⁻¹)
  have hcm : cτ ^ (p - 1) = 1 := by
    change (↑((χ τ)⁻¹) : R) ^ (p - 1) = 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, hχτ, inv_one, Units.val_one]
  have hce : cτ ^ orderOf τ = 1 := by
    change (↑((χ τ)⁻¹) : R) ^ orderOf τ = 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, pow_orderOf_eq_one,
      map_one, inv_one, Units.val_one]
  let eu := isUnit_padic_natCast p (orderOf τ) hpe
  let invE : R := PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p])
  have hE : invE * (orderOf τ : R) = 1 := by
    have hUnit : (↑eu.unit⁻¹ : ℤ_[p]) * (orderOf τ : ℤ_[p]) = 1 :=
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans
        (Units.inv_mul eu.unit)
    change PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p]) *
      (orderOf τ : ZMod (p ^ k)) = 1
    rw [← map_natCast (PadicInt.toZModPow k), ← map_mul, hUnit, map_one]
  have hAverage (z : R) :
      weightedInertiaAverage ρ cτ τ (orderOf τ) invE z = z :=
    weightedInertiaAverage_eq_self ρ cτ (χ τ : R) τ (orderOf τ) invE z
      (Units.inv_mul (χ τ)) hE rfl
  have hSigma (z : R) : ρ σ z = PadicInt.toZModPow k (g : ℤ_[p]) • z := by
    change (χ σ : R) * z = _
    rw [show (χ σ : R) = PadicInt.toZModPow k (g : ℤ_[p]) from hχσ]
    rfl
  have hPower (z : R) : (p ^ depth) • z = 0 := by
    have hCast : ((p ^ depth : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R (p ^ k) _).mpr (pow_dvd_pow p hkd)
    rw [← Nat.cast_smul_eq_nsmul R, hCast, zero_smul]
  have hFr : F r.val = 1 := by
    rw [hr, relativeWildRelator_eq, map_wildRelator]
    rw [← relativeTameSection_sigma p f n, ← relativeTameSection_tau p f n]
    change wildRelator p f n depth g β a b
      (F (s (TamePresentation.sigma (p ^ f)))) (F (s (TamePresentation.tau (p ^ f))))
      (fun i => F (x i).val) = 1
    rw [hFSection, hFSection]
    have hWild : (fun i => F (x i).val) =
        fun i => SemidirectProduct.inl (φ (x i)) := funext fun i => hFKer (x i)
    rw [hWild]
    change wildRelator p f n depth g β a b (SemidirectProduct.inr σ)
      (SemidirectProduct.inr τ) (fun i => SemidirectProduct.inl
        (Multiplicative.ofAdd ((φ (x i)).toAdd))) = 1
    rw [wildRelator_eq_inl_weightedInertiaAverage p k ρ hp f n depth g β a b σ τ ht
      (fun i => (φ (x i)).toAdd) cτ hβ (orderOf τ) (orderOf_pos τ) hpe
      (pow_orderOf_eq_one τ) hcm hce]
    change SemidirectProduct.inl (Multiplicative.ofAdd
      (PadicInt.toZModPow k (g : ℤ_[p]) •
        weightedInertiaAverage ρ cτ τ (orderOf τ) invE (φ (x 0)).toAdd -
        ρ σ (φ (x 0)).toAdd + (p ^ depth) • (φ (x 1)).toAdd)) = (1 : E)
    rw [hAverage, hSigma, hPower, sub_self, zero_add, ofAdd_zero, map_one]
  let rP : P := ⟨r.val, hrP⟩
  have hZero : φ rP = 1 := by
    have he := hFKer rP
    change F r.val = _ at he
    rw [hFr] at he
    exact congrArg SemidirectProduct.left he.symm
  have hTraceR := hTrace r (MonoidHom.mem_ker.mp hrP)
  change (φ rP).toAdd = _ at hTraceR
  rw [← hTraceR]
  exact congrArg Multiplicative.toAdd hZero

end JannsenWingberg.FiniteExtensionModel
