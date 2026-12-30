/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicCharacter
public import Nyll.JannsenWingberg.Cohomology.ModelRegularCharacters
public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
public import Nyll.JannsenWingberg.Lifting.SplitCharacters
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame

/-!
# Realization of the model wild character coordinates

The cyclotomic and right regular characters on an open model subgroup
combine to give every generator assignment of the expected wild module.
-/

@[expose] public section

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- All pairs of a cyclotomic scalar and a regular coefficient function occur
as marked generator values of a right-translation equivariant wild character. -/
theorem exists_equivariant_wild_character (hp : 2 < p)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (hκ : Function.Surjective κ)
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1) (b : ZMod (p ^ 1)) (a : Δ → ZMod (p ^ 1)) :
    let P := (tameProjection p h).toMonoidHom.ker
    ∃ (ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ 1)))) (x₀ x₁ : P),
      x₀.val = generator p h .wildZero ∧ x₁.val = generator p h .wildOne ∧
      (∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
        ψ (tameAction p h t x) δ = ψ x (δ * κ t)) ∧
      (∀ δ : Δ, (ψ x₀ δ).toAdd = b * PadicInt.toZModPow 1 (↑(χ δ) : ℤ_[p])) ∧
      ∀ δ : Δ, (ψ x₁ δ).toAdd = a δ := by
  intro P
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ 1)
  let A := Multiplicative R
  let K := (κ.comp (tameProjection p h)).toMonoidHom.ker
  let tr : ZMod p ≃+* R := ZMod.ringEquivCongr (pow_one p).symm
  obtain ⟨c₀, u₀, u₁, hu₀, hu₁, hc₀₀, hc₀₁, hχConj⟩ :=
    exists_cofinal_cyclotomic_character p h κ χ hχσ hχτ hh
  obtain ⟨c₁, v₀, v₁, hv₀, hv₁, hReg, _⟩ :=
    exists_cofinal_regular_character p h hp κ (fun δ => tr.symm (a δ))
  have huv₀ : u₀ = v₀ := Subtype.ext (hu₀.trans hv₀.symm)
  have huv₁ : u₁ = v₁ := Subtype.ext (hu₁.trans hv₁.symm)
  let scale : A →ₜ* A :=
    ⟨AddMonoidHom.toMultiplicative (LinearMap.mulLeft R b).toAddMonoidHom,
      continuous_of_discreteTopology⟩
  let liftCoeff : Multiplicative (ZMod p) →ₜ* A :=
    ⟨(AddEquiv.toMultiplicative tr.toAddEquiv).toMonoidHom, continuous_of_discreteTopology⟩
  let c : K →ₜ* A := (scale.comp c₀) * (liftCoeff.comp c₁)
  have hPK : P ≤ K := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change κ (tameProjection p h x) = 1
    rw [show tameProjection p h x = 1 from MonoidHom.mem_ker.mp hx, map_one]
  let i : P →ₜ* K :=
    ⟨Subgroup.inclusion hPK, continuous_subtypeVal.subtype_mk _⟩
  have hρ (t : TamePresentation.Carrier p) : Continuous (tameAction p h t : P → P) :=
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv P (tameSection p h t)).continuous_toFun
  have hinvariant (t : κ.toMonoidHom.ker) (x : P) :
      (c.comp i) (tameAction p h t.val x) = (c.comp i) x := by
    let s : K := ⟨tameSection p h t.val, MonoidHom.mem_ker.mpr (by
      change κ (tameProjection p h (tameSection p h t.val)) = 1
      have hs := DFunLike.congr_fun (tameProjection_comp_tameSection p h) t.val
      change tameProjection p h (tameSection p h t.val) = t.val at hs
      rw [hs]
      exact MonoidHom.mem_ker.mp t.property)⟩
    have hc : i (tameAction p h t.val x) = s * i x * s⁻¹ := Subtype.ext rfl
    change c (i (tameAction p h t.val x)) = c (i x)
    rw [hc, map_mul, map_mul, map_inv, mul_comm (c s), mul_assoc, mul_inv_cancel, mul_one]
  let ψ := invariantCharacterEquivRightTranslation (tameAction p h) hρ κ.toMonoidHom hκ
    ⟨c.comp i, hinvariant⟩
  let x₀ : P := ⟨generator p h .wildZero, MonoidHom.mem_ker.mpr (tameProjection_wildZero p h)⟩
  let x₁ : P := ⟨generator p h .wildOne, MonoidHom.mem_ker.mpr (tameProjection_wildOne p h)⟩
  have hψ (t : TamePresentation.Carrier p) (x : P) :
      ψ.val x (κ t) = c (i (tameAction p h t x)) :=
    invariantCharacterEquivRightTranslation_apply
      (tameAction p h) hρ κ.toMonoidHom hκ ⟨c.comp i, hinvariant⟩ t x
  refine ⟨ψ.val, x₀, x₁, rfl, rfl, ψ.property, ?_, ?_⟩
  · intro δ
    obtain ⟨t, rfl⟩ := hκ δ
    rw [hψ]
    have hi : i (tameAction p h t x₀) = MulAut.conjNormal (tameSection p h t) u₀ := by
      apply Subtype.ext
      change tameSection p h t * (x₀ : Carrier p h) * (tameSection p h t)⁻¹ =
        tameSection p h t * (u₀ : Carrier p h) * (tameSection p h t)⁻¹
      rw [hu₀]
    rw [hi]
    change b * (c₀ (MulAut.conjNormal (tameSection p h t) u₀)).toAdd +
        tr (c₁ (MulAut.conjNormal (tameSection p h t) u₀)).toAdd =
      b * PadicInt.toZModPow 1 (↑(χ (κ t)) : ℤ_[p])
    rw [hχConj, hc₀₀, mul_one, huv₀, (hReg t).1, map_zero, add_zero]
  · intro δ
    obtain ⟨t, rfl⟩ := hκ δ
    rw [hψ]
    have hi : i (tameAction p h t x₁) = MulAut.conjNormal (tameSection p h t) u₁ := by
      apply Subtype.ext
      change tameSection p h t * (x₁ : Carrier p h) * (tameSection p h t)⁻¹ =
        tameSection p h t * (u₁ : Carrier p h) * (tameSection p h t)⁻¹
      rw [hu₁]
    rw [hi]
    change b * (c₀ (MulAut.conjNormal (tameSection p h t) u₁)).toAdd +
        tr (c₁ (MulAut.conjNormal (tameSection p h t) u₁)).toAdd = a (κ t)
    rw [hχConj, hc₀₁, mul_zero, mul_zero, zero_add, huv₁, (hReg t).2,
      RingEquiv.apply_symm_apply]

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation ProCGroups ProCGroups.Presentations ProCGroups.ProC

/-- Every scalar cyclotomic coordinate and every one of the `n` regular profiles
is realized by an actual character of the same full-model open subgroup over
`ZMod (p ^ s)`. The original tame generators, integer choices and relator are retained. -/
theorem exists_cofinal_integral_character
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n s : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (χ : Δ →* (ZMod (p ^ s))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ s)) =
      PadicInt.toZModPow s (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow s
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ s)) ^ j)
    (c₀ : ZMod (p ^ s)) (v : Fin n → Δ → ZMod (p ^ s)) :
    let K := (κ.comp (tameProjection p f n s g β a b hf)).toMonoidHom.ker
    ∃ (c : K →ₜ* Multiplicative (ZMod (p ^ s))) (x : Fin (n + 1) → K),
      (∀ i, (x i).val = generator p f n s g β a b (Sum.inr i)) ∧
      (∀ t : TamePresentation.Carrier (p ^ f),
        (c (MulAut.conjNormal (tameSection p f n s g β a b t) (x 0))).toAdd =
          c₀ * (χ (κ t) : ZMod (p ^ s))) ∧
      (∀ (i : Fin n) (t : TamePresentation.Carrier (p ^ f)),
        (c (MulAut.conjNormal (tameSection p f n s g β a b t) (x i.succ))).toAdd =
          v i (κ t)) ∧
      ∀ z : K, (∃ t, z.val = tameSection p f n s g β a b t) → (c z).toAdd = 0 := by
  classical
  intro K
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ s)
  let B := Δ → R
  let A := Multiplicative B
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let σ := κ (TamePresentation.sigma (p ^ f))
  let τ := κ (TamePresentation.tau (p ^ f))
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : A →* E := SemidirectProduct.inl
  let π : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let z₀ : B := fun δ => c₀ * (χ δ : R)
  let z : Fin (n + 1) → B := Fin.cases z₀ v
  let zN (i : ℕ) : B := if hi : i < n + 1 then z ⟨i, hi⟩ else 0
  let w : Generator n → E
    | .inl .frobenius => inr σ
    | .inl .inertia => inr τ
    | .inr i => inl (Multiplicative.ofAdd (z i))
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change κ (TamePresentation.sigma (p ^ f)) * κ (TamePresentation.tau (p ^ f)) *
      (κ (TamePresentation.sigma (p ^ f)))⁻¹ = κ (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hpe : ¬ p ∣ orderOf τ := by
    have hcop := orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) hTame
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff hf (orderOf τ) p).mp hcop).symm
  let cτ : R := ↑((χ τ)⁻¹)
  have hcm : cτ ^ (p - 1) = 1 := by
    change (↑((χ τ)⁻¹) : R) ^ (p - 1) = 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, hχτ, inv_one, Units.val_one]
  have hce : cτ ^ orderOf τ = 1 := by
    change (↑((χ τ)⁻¹) : R) ^ orderOf τ = 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, pow_orderOf_eq_one,
      map_one, inv_one, Units.val_one]
  let eu := isUnit_padic_natCast p (orderOf τ) hpe
  let invE : R := PadicInt.toZModPow s (↑eu.unit⁻¹ : ℤ_[p])
  have hE : invE * (orderOf τ : R) = 1 := by
    have hu : (↑eu.unit⁻¹ : ℤ_[p]) * (orderOf τ : ℤ_[p]) = 1 :=
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans
        (Units.inv_mul eu.unit)
    change PadicInt.toZModPow s (↑eu.unit⁻¹ : ℤ_[p]) *
      (orderOf τ : ZMod (p ^ s)) = 1
    rw [← map_natCast (PadicInt.toZModPow s), ← map_mul, hu, map_one]
  have hEigen (δ : Δ) : ρ δ z₀ = (χ δ : R) • z₀ := by
    funext ε
    change c₀ * (χ (ε * δ) : R) = (χ δ : R) * (c₀ * (χ ε : R))
    rw [map_mul, Units.val_mul]
    ring
  have hNorm : weightedInertiaAverage ρ cτ τ (orderOf τ) invE z₀ = z₀ :=
    weightedInertiaAverage_eq_self ρ cτ (χ τ : R) τ (orderOf τ) invE z₀
      (Units.inv_mul (χ τ)) hE (hEigen τ)
  have hZero : zN 0 = z₀ := by
    dsimp only [zN]
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hSeq : wildSequence n w = fun i => inl (Multiplicative.ofAdd (zN i)) := by
    funext i
    unfold wildSequence zN
    split_ifs <;> rfl
  have ht : TamePresentation.relator (p ^ f) (w (.inl .frobenius))
      (w (.inl .inertia)) = 1 := by
    apply (TamePresentation.relator_eq_one_iff (p ^ f) _ _).mpr
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hTame]
  have hr : wildRelator p f n s g β a b (w (.inl .frobenius))
      (w (.inl .inertia)) (wildSequence n w) = 1 := by
    rw [hSeq]
    change wildRelator p f n s g β a b (inr σ) (inr τ)
      (fun i => inl (Multiplicative.ofAdd (zN i))) = 1
    rw [wildRelator_eq_inl_weightedInertiaAverage p s ρ hp f n s g β a b σ τ hTame
      zN cτ hβ (orderOf τ) (orderOf_pos τ) hpe (pow_orderOf_eq_one τ) hcm hce]
    change inl (Multiplicative.ofAdd
      (PadicInt.toZModPow s (g : ℤ_[p]) •
        weightedInertiaAverage ρ cτ τ (orderOf τ) invE (zN 0) -
        ρ σ (zN 0) + (p ^ s) • zN 1)) = 1
    rw [hZero, hNorm, hEigen, show (χ σ : R) = PadicInt.toZModPow s (g : ℤ_[p]) from hχσ,
      sub_self, zero_add, ← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul,
      ofAdd_zero, map_one]
  let N := closedNormalClosure (Set.range (fun i : Fin (n + 1) => w (.inr i)))
  have hN : N ≤ π.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal
    · exact π.isClosed_ker
    · rintro _ ⟨i, rfl⟩
      exact MonoidHom.mem_ker.mpr rfl
  have hP : IsPGroup p N := by
    intro y
    refine ⟨s, ?_⟩
    apply Subtype.ext
    have hy := MonoidHom.mem_ker.mp (hN y.property)
    have hInl : y.val = inl y.val.left := SemidirectProduct.ext rfl hy
    change y.val ^ (p ^ s) = 1
    rw [hInl, ← map_pow]
    change inl (Multiplicative.ofAdd ((p ^ s) • y.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    exact ⟨inferInstance, hP.to_quotient (U : Subgroup N)⟩
  let F := lift p f n s g β a b w ht hr hw
  have hF (i : Generator n) : F (generator p f n s g β a b i) = w i :=
    lift_generator p f n s g β a b w ht hr hw i
  have hMark : π.comp F = κ.comp (tameProjection p f n s g β a b hf) := by
    apply hom_ext p f n s g β a b
    intro i
    change π (F (generator p f n s g β a b i)) =
      κ (tameProjection p f n s g β a b hf (generator p f n s g β a b i))
    rw [hF]
    cases i with
    | inl t =>
        cases t with
        | frobenius => exact congrArg κ (tameProjection_frobenius p f n s g β a b hf).symm
        | inertia => exact congrArg κ (tameProjection_inertia p f n s g β a b hf).symm
    | inr i => rw [tameProjection_wild, map_one]; rfl
  let ι : Δ →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (tameSection p f n s g β a b) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (tameSection p f n s g β a b (TamePresentation.sigma (p ^ f))) = inr σ
      rw [tameSection_frobenius, hF]
    · change F (tameSection p f n s g β a b (TamePresentation.tau (p ^ f))) = inr τ
      rw [tameSection_inertia, hF]
  have hSection_apply (t : TamePresentation.Carrier (p ^ f)) :
      F (tameSection p f n s g β a b t) = inr (κ t) := DFunLike.congr_fun hSection t
  have hRight (y : K) : (F y.val).right = 1 := by
    change (π.comp F) y.val = 1
    rw [hMark]
    exact MonoidHom.mem_ker.mp y.property
  let c : K →ₜ* Multiplicative R :=
    { toFun := fun y => Multiplicative.ofAdd ((F y.val).left.toAdd 1)
      continuous_toFun := by
        have hc : Continuous (fun e : E => Multiplicative.ofAdd (e.left.toAdd 1)) :=
          continuous_of_discreteTopology
        exact hc.comp (F.continuous_toFun.comp continuous_subtypeVal)
      map_one' := by
        change Multiplicative.ofAdd ((F 1).left.toAdd 1) = 1
        rw [map_one]
        rfl
      map_mul' y u := by
        change Multiplicative.ofAdd ((F (y.val * u.val)).left.toAdd 1) =
          Multiplicative.ofAdd ((F y.val).left.toAdd 1 + (F u.val).left.toAdd 1)
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply]
        rfl }
  let x (i : Fin (n + 1)) : K := ⟨generator p f n s g β a b (.inr i),
    MonoidHom.mem_ker.mpr (by
      change κ (tameProjection p f n s g β a b hf _) = 1
      rw [tameProjection_wild, map_one])⟩
  have hEval (i : Fin (n + 1)) (t : TamePresentation.Carrier (p ^ f)) :
      (c (MulAut.conjNormal (tameSection p f n s g β a b t) (x i))).toAdd = z i (κ t) := by
    change (F (tameSection p f n s g β a b t * generator p f n s g β a b (.inr i) *
      (tameSection p f n s g β a b t)⁻¹)).left.toAdd 1 = z i (κ t)
    rw [map_mul, map_mul, map_inv, hF, hSection_apply]
    change (inr (κ t) * inl (Multiplicative.ofAdd (z i)) * (inr (κ t))⁻¹).left.toAdd 1 =
      z i (κ t)
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    change z i (1 * κ t) = z i (κ t)
    rw [one_mul]
  refine ⟨c, x, fun _ => rfl, fun t => hEval 0 t, fun i t => hEval i.succ t, ?_⟩
  rintro y ⟨t, ht⟩
  change (F y.val).left.toAdd 1 = 0
  rw [ht, hSection_apply]
  rfl

/-- The same integral character supplies all prescribed coordinates of an equivariant
wild character. Its action is conjugation by the original tame section. -/
theorem exists_equivariant_integral_wild_character
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n s : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (hκ : Function.Surjective κ)
    (χ : Δ →* (ZMod (p ^ s))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ s)) =
      PadicInt.toZModPow s (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow s
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ s)) ^ j)
    (c₀ : ZMod (p ^ s)) (v : Fin n → Δ → ZMod (p ^ s)) :
    let P := (tameProjection p f n s g β a b hf).toMonoidHom.ker
    ∃ (ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ s)))) (x : Fin (n + 1) → P),
      (∀ i, (x i).val = generator p f n s g β a b (Sum.inr i)) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (y : P) (δ : Δ),
        ψ (MulAut.conjNormal (tameSection p f n s g β a b t) y) δ = ψ y (δ * κ t)) ∧
      (∀ δ, (ψ (x 0) δ).toAdd = c₀ * (χ δ : ZMod (p ^ s))) ∧
      ∀ (i : Fin n) (δ : Δ), (ψ (x i.succ) δ).toAdd = v i δ := by
  intro P
  let π := tameProjection p f n s g β a b hf
  let sectionT := tameSection p f n s g β a b
  let K := (κ.comp π).toMonoidHom.ker
  let ρ : TamePresentation.Carrier (p ^ f) →* MulAut P :=
    (MulAut.conjNormal : Carrier p f n s g β a b →* MulAut P).comp sectionT.toMonoidHom
  have hρ (t : TamePresentation.Carrier (p ^ f)) : Continuous (ρ t : P → P) :=
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv P (sectionT t)).continuous_toFun
  obtain ⟨c, u, hu, h₀, hV, _⟩ :=
    exists_cofinal_integral_character p hp f n s hf g β a b κ χ hχσ hχτ hβ c₀ v
  have hPK : P ≤ K := by
    intro y hy
    apply MonoidHom.mem_ker.mpr
    change κ (π y) = 1
    rw [show π y = 1 from MonoidHom.mem_ker.mp hy, map_one]
  let inclusion : P →ₜ* K :=
    ⟨Subgroup.inclusion hPK, continuous_subtypeVal.subtype_mk _⟩
  have hSection (t : TamePresentation.Carrier (p ^ f)) : π (sectionT t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p f n s g β a b hf) t
  have hInvariant (t : κ.toMonoidHom.ker) (y : P) :
      (c.comp inclusion) (ρ t.val y) = (c.comp inclusion) y := by
    let z : K := ⟨sectionT t.val, MonoidHom.mem_ker.mpr (by
      change κ (π (sectionT t.val)) = 1
      rw [hSection]
      exact MonoidHom.mem_ker.mp t.property)⟩
    have hz : inclusion (ρ t.val y) = z * inclusion y * z⁻¹ := Subtype.ext rfl
    change c (inclusion (ρ t.val y)) = c (inclusion y)
    rw [hz, map_mul, map_mul, map_inv, mul_comm (c z), mul_assoc, mul_inv_cancel, mul_one]
  let ψ := invariantCharacterEquivRightTranslation ρ hρ κ.toMonoidHom hκ
    ⟨c.comp inclusion, hInvariant⟩
  let x (i : Fin (n + 1)) : P := ⟨generator p f n s g β a b (.inr i),
    MonoidHom.mem_ker.mpr (tameProjection_wild p f n s g β a b hf i)⟩
  have hEval (t : TamePresentation.Carrier (p ^ f)) (i : Fin (n + 1)) :
      ψ.val (x i) (κ t) = c (MulAut.conjNormal (sectionT t) (u i)) := by
    have supplied := invariantCharacterEquivRightTranslation_apply ρ hρ κ.toMonoidHom hκ
      ⟨c.comp inclusion, hInvariant⟩ t (x i)
    have hSame : inclusion (ρ t (x i)) = MulAut.conjNormal (sectionT t) (u i) := by
      apply Subtype.ext
      change sectionT t * generator p f n s g β a b (.inr i) * (sectionT t)⁻¹ =
        sectionT t * (u i).val * (sectionT t)⁻¹
      rw [hu]
    exact supplied.trans (congrArg c hSame)
  refine ⟨ψ.val, x, fun _ => rfl, ψ.property, ?_, ?_⟩
  · intro δ
    obtain ⟨t, rfl⟩ := hκ δ
    rw [hEval]
    exact h₀ t
  · intro i δ
    obtain ⟨t, rfl⟩ := hκ δ
    rw [hEval]
    exact hV i t

end JannsenWingberg.FiniteExtensionModel
