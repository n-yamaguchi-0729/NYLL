/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.ProCGroups.GroupTheory.SplitSemidirect
public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterExistence
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame
public import Nyll.JannsenWingberg.Presentation.ModelTame

/-!
# The wild character coordinates of the presented group

In regular coefficients, the linearized wild relation restricts the first wild coordinate
to the cyclotomic line. Evaluation on the two wild generators determines the map.
-/

@[expose] public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Generation
open scoped commutatorElement

private theorem angleWord_eq_conj_of_wildRelator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ) (σ τ x₀ x₁ : G)
    (hp : x₁ ^ p = 1) (hc : ⁅x₁, wildAuxiliary p h σ τ x₁⁆ = 1)
    (hr : wildRelator p h σ τ x₀ x₁ = 1) : angleWord p h x₀ τ = σ * x₀ * σ⁻¹ := by
  rw [commutatorElement_def] at hc
  have hEq : (σ * x₀ * σ⁻¹)⁻¹ * angleWord p h x₀ τ = 1 := by
    simpa only [wildRelator, hp, hc, mul_one] using hr
  exact (inv_mul_eq_one.mp hEq).symm

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

omit [Finite Δ] in
private theorem eigenvalues_of_scaled_average_eq_translation {R : Type*} [CommRing R]
    (q : ℕ) (κ : TamePresentation.Carrier q →ₜ* Δ) (χ : Δ →* Rˣ)
    (a : Δ → R) (invOrder : R)
    (he : invOrder * (orderOf (κ (TamePresentation.tau q)) : R) = 1)
    (ha : (χ (κ (TamePresentation.sigma q)) : R) •
        weightedInertiaAverage characterRightTranslationAction
          (↑((χ (κ (TamePresentation.tau q)))⁻¹) : R) (κ (TamePresentation.tau q))
          (orderOf (κ (TamePresentation.tau q))) invOrder a =
      characterRightTranslationAction (κ (TamePresentation.sigma q)) a)
    (hκ : Function.Surjective κ) : ∀ δ, a δ = (χ δ : R) * a 1 := by
  let σ := κ (TamePresentation.sigma q)
  let τ := κ (TamePresentation.tau q)
  let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction
  let b : R := ↑((χ τ)⁻¹)
  let c : R := ↑(χ τ)
  have hbc : b * c = 1 := Units.inv_mul (χ τ)
  have heτ : τ ^ orderOf τ = 1 := pow_orderOf_eq_one τ
  have heb : b ^ orderOf τ = 1 := by
    change (↑((χ τ)⁻¹) : R) ^ orderOf τ = 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, heτ, map_one,
      inv_one, Units.val_one]
  have hConj : σ * τ * σ⁻¹ = τ ^ q := by
    change κ (TamePresentation.sigma q) * κ (TamePresentation.tau q) *
      (κ (TamePresentation.sigma q))⁻¹ = κ (TamePresentation.tau q) ^ q
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hcp : c ^ q = c := by
    have hUnit : χ τ ^ q = χ τ := by
      calc
        χ τ ^ q = χ (σ * τ * σ⁻¹) := by rw [hConj, map_pow]
        _ = χ τ := by
          rw [map_mul, map_mul, map_inv, mul_comm (χ σ), mul_assoc,
            mul_inv_cancel, mul_one]
    exact congrArg (fun x : Rˣ => (x : R)) hUnit
  have hTame : σ * τ = τ ^ q * σ := (mul_inv_eq_iff_eq_mul).mp hConj
  have ha' : (χ σ : R) • weightedInertiaAverage ρ b τ (orderOf τ) invOrder a = ρ σ a := ha
  have hτShift : ρ τ (ρ σ a) = c • ρ σ a := by
    calc
      ρ τ (ρ σ a) = (χ σ : R) •
          ρ τ (weightedInertiaAverage ρ b τ (orderOf τ) invOrder a) := by
        rw [← ha', LinearEquiv.map_smul]
      _ = (χ σ : R) • (c • weightedInertiaAverage ρ b τ (orderOf τ) invOrder a) :=
        congrArg ((χ σ : R) • ·)
          (weightedInertiaAverage_eigen ρ b c τ (orderOf τ) invOrder a hbc heb heτ)
      _ = c • ρ σ a := by rw [smul_comm, ha']
  have hτPow (n : ℕ) : ρ (τ ^ n) (ρ σ a) = c ^ n • ρ σ a := by
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, one_apply_eq_self, one_smul]
    | succ n ih =>
      rw [pow_succ' τ, map_mul, mul_apply_eq_comp, ih, LinearEquiv.map_smul,
        hτShift, smul_smul, pow_succ c n]
  have hτa : ρ τ a = c • a := by
    apply (ρ σ).injective
    rw [← mul_apply_eq_comp, ← map_mul, hTame, map_mul, mul_apply_eq_comp, hτPow,
      hcp, LinearEquiv.map_smul]
  have hσa : ρ σ a = (χ σ : R) • a := ha'.symm.trans
    (congrArg ((χ σ : R) • ·)
      (weightedInertiaAverage_eq_self ρ b c τ (orderOf τ) invOrder a hbc he hτa))
  let D : Subgroup Δ :=
    { carrier := {t | ρ t a = (χ t : R) • a}
      one_mem' := by
        change ρ 1 a = (χ 1 : R) • a
        rw [map_one, map_one, Units.val_one, one_apply_eq_self, one_smul]
      mul_mem' := by
        intro x y hx hy
        change ρ x a = (χ x : R) • a at hx
        change ρ y a = (χ y : R) • a at hy
        change ρ (x * y) a = (χ (x * y) : R) • a
        rw [map_mul, map_mul, mul_apply_eq_comp, hy, LinearEquiv.map_smul, hx,
          smul_smul, Units.val_mul, mul_comm (χ y : R)]
      inv_mem' := by
        intro x hx
        change ρ x a = (χ x : R) • a at hx
        change ρ x⁻¹ a = (χ x⁻¹ : R) • a
        apply (ρ x).injective
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
          LinearEquiv.map_smul, hx, smul_smul, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one, one_smul] }
  have hDσ : σ ∈ D := hσa
  have hDτ : τ ∈ D := hτa
  have hDense :
      (Subgroup.closure (Set.range (TamePresentation.generator q))).topologicalClosure = ⊤ :=
    TamePresentation.topologicallyGenerates_range_generator q
  have hFull : (⊤ : Subgroup (TamePresentation.Carrier q)) ≤ D.comap κ.toMonoidHom := by
    rw [← hDense]
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      cases i
      · exact hDσ
      · exact hDτ
    · exact (isClosed_discrete (D : Set Δ)).preimage κ.continuous_toFun
  intro δ
  obtain ⟨t, rfl⟩ := hκ δ
  have hAt : ρ (κ t) a = (χ (κ t) : R) • a := hFull (Subgroup.mem_top t)
  have hOne := congrFun hAt 1
  change a (1 * κ t) = (χ (κ t) : R) * a 1 at hOne
  simpa only [one_mul] using hOne

omit [Finite Δ] in
private theorem eigenvalues_of_average_eq_translation (κ : TamePresentation.Carrier p →ₜ* Δ)
    (χ : Δ →* ℤ_[p]ˣ) (hσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hτ : χ (κ (TamePresentation.tau p)) = h) (_hh : h ^ (p - 1) = 1)
    (a : Δ → ZMod (p ^ 1)) (invOrder : ZMod (p ^ 1))
    (he : invOrder * (orderOf (κ (TamePresentation.tau p)) : ZMod (p ^ 1)) = 1)
    (ha : weightedInertiaAverage characterRightTranslationAction
        (PadicInt.toZModPow 1 (↑h⁻¹ : ℤ_[p])) (κ (TamePresentation.tau p))
        (orderOf (κ (TamePresentation.tau p))) invOrder a =
      characterRightTranslationAction (κ (TamePresentation.sigma p)) a)
    (hκ : Function.Surjective κ) :
    ∀ δ, a δ = PadicInt.toZModPow 1 (↑(χ δ) : ℤ_[p]) * a 1 := by
  let red : ℤ_[p] →+* ZMod (p ^ 1) := PadicInt.toZModPow 1
  let χR : Δ →* (ZMod (p ^ 1))ˣ := (Units.map red.toMonoidHom).comp χ
  apply eigenvalues_of_scaled_average_eq_translation p κ χR a invOrder he _ hκ
  change red (↑(χ (κ (TamePresentation.sigma p))) : ℤ_[p]) •
      weightedInertiaAverage characterRightTranslationAction
        (red (↑((χ (κ (TamePresentation.tau p)))⁻¹) : ℤ_[p]))
        (κ (TamePresentation.tau p)) (orderOf (κ (TamePresentation.tau p))) invOrder a = _
  rw [hσ, hτ, Units.val_one, map_one, one_smul]
  exact ha

/-- The image of the first wild generator at the identity coordinate and the complete image
of the second wild generator determine a right-translation equivariant wild character. -/
theorem wildRightTranslationCoordinates_injective (hp : 2 < p)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (hκ : Function.Surjective κ)
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let P := (tameProjection p h).toMonoidHom.ker
    let x₀ : P := ⟨generator p h .wildZero, MonoidHom.mem_ker.mpr (tameProjection_wildZero p h)⟩
    let x₁ : P := ⟨generator p h .wildOne, MonoidHom.mem_ker.mpr (tameProjection_wildOne p h)⟩
    Function.Injective (fun ψ : {ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ 1))) //
        ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
          ψ (tameAction p h t x) δ = ψ x (δ * κ t)} =>
      ((ψ.val x₀ 1).toAdd, fun δ => (ψ.val x₁ δ).toAdd)) := by
  intro P x₀ x₁
  let R := ZMod (p ^ 1)
  let B := Δ → R
  let A := Multiplicative B
  let W := {ψ : P →ₜ* (Δ → Multiplicative R) //
      ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
        ψ (tameAction p h t x) δ = ψ x (δ * κ t)}
  let : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let i : A →* E := SemidirectProduct.inl
  let s : Δ →* E := SemidirectProduct.inr
  let d : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let c (ψ : W) : P →ₜ* A := ψ.val
  let q := tameProjection p h
  let j := tameSection p h
  let m := splitTameMulEquiv p h
  have hj (t : TamePresentation.Carrier p) : q (j t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) t
  let n (g : Carrier p h) : P := ⟨g * (j (q g))⁻¹, MonoidHom.mem_ker.mpr (by
    change q (g * (j (q g))⁻¹) = 1
    rw [map_mul, map_inv, hj, mul_inv_cancel])⟩
  have hn : Continuous n :=
    (continuous_id.mul (j.continuous_toFun.comp q.continuous_toFun).inv).subtype_mk _
  have hn_ker (z : P) : n z.val = z := Subtype.ext (by
    change z.val * (j (q z.val))⁻¹ = z.val
    rw [show q z.val = 1 from MonoidHom.mem_ker.mp z.property, map_one, inv_one, mul_one])
  have hn_section (t : TamePresentation.Carrier p) : n (j t) = 1 := Subtype.ext (by
    change j t * (j (q (j t)))⁻¹ = 1
    rw [hj, mul_inv_cancel])
  have hm (g : Carrier p h) : m.symm g = ⟨n g, q g⟩ := by
    apply m.injective
    rw [m.apply_symm_apply]
    change g = (g * (j (q g))⁻¹) * j (q g)
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hAction (ψ : W) (t : TamePresentation.Carrier p) :
      (i.comp (c ψ).toMonoidHom).comp (tameAction p h t).toMonoidHom =
        (MulAut.conj (s (κ t))).toMonoidHom.comp (i.comp (c ψ).toMonoidHom) := by
    apply MonoidHom.ext
    intro z
    change i (c ψ (tameAction p h t z)) = s (κ t) * i (c ψ z) * (s (κ t))⁻¹
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg i
    apply Multiplicative.toAdd.injective
    funext δ
    exact congrArg Multiplicative.toAdd (ψ.property t z δ)
  let L (ψ : W) := SemidirectProduct.lift (i.comp (c ψ).toMonoidHom)
    (s.comp κ.toMonoidHom) (hAction ψ)
  have hL (ψ : W) (g : Carrier p h) :
      L ψ (m.symm g) = i (c ψ (n g)) * s (κ (q g)) := by
    rw [hm]
    rfl
  let F (ψ : W) : Carrier p h →ₜ* E :=
    { toMonoidHom := (L ψ).comp m.symm.toMonoidHom
      continuous_toFun := by
        change Continuous (fun g => L ψ (m.symm g))
        simp only [hL]
        exact (continuous_of_discreteTopology.comp ((c ψ).continuous_toFun.comp hn)).mul
          (continuous_of_discreteTopology.comp (κ.continuous_toFun.comp q.continuous_toFun)) }
  have hF_ker (ψ : W) (z : P) : F ψ z.val = i (c ψ z) := by
    change L ψ (m.symm z.val) = _
    rw [hL, hn_ker, show q z.val = 1 from MonoidHom.mem_ker.mp z.property, map_one, map_one,
      mul_one]
  have hF_section (ψ : W) (t : TamePresentation.Carrier p) : F ψ (j t) = s (κ t) := by
    change L ψ (m.symm (j t)) = _
    rw [hL, hn_section, map_one, map_one, one_mul, hj]
  let σ := κ (TamePresentation.sigma p)
  let τ := κ (TamePresentation.tau p)
  have hTame : σ * τ * σ⁻¹ = τ ^ p := by
    change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hFσ (ψ : W) : F ψ (generator p h .frobenius) = s σ := by
    rw [← tameSection_frobenius p h]
    exact hF_section ψ _
  have hFτ (ψ : W) : F ψ (generator p h .inertia) = s τ := by
    rw [← tameSection_inertia p h]
    exact hF_section ψ _
  have hLine (ψ : W) (δ : Δ) :
      (ψ.val x₀ δ).toAdd = PadicInt.toZModPow 1 (↑(χ δ) : ℤ_[p]) * (ψ.val x₀ 1).toAdd := by
    let v := c ψ x₀
    let w := c ψ x₁
    let y := wildAuxiliary p h (s σ) (s τ) (i w)
    have hy : y = i y.left := by
      apply SemidirectProduct.ext (show y.left = (i y.left).left from rfl)
      change d (wildAuxiliary p h (s σ) (s τ) (i w)) = 1
      rw [map_wildAuxiliary]
      change wildAuxiliary p h σ τ 1 = 1
      exact wildAuxiliary_one_of_tame_relation p hp h σ τ hTame
    have hComm : ⁅i w, y⁆ = 1 := by
      apply commutatorElement_eq_one_iff_commute.mpr
      rw [hy]
      exact (Commute.all w y.left).map i
    have hpCast : (p : R) = 0 :=
      (congrArg (Nat.cast : ℕ → R) (pow_one p).symm).trans (ZMod.natCast_self (p ^ 1))
    have hPow : (i w) ^ p = 1 := by
      rw [← map_pow]
      change i (Multiplicative.ofAdd (p • w.toAdd)) = 1
      rw [← Nat.cast_smul_eq_nsmul R, hpCast, zero_smul, ofAdd_zero, map_one]
    have hr : wildRelator p h (s σ) (s τ) (i v) (i w) = 1 := by
      have hr := congrArg (F ψ) (wild_relation p h)
      rw [map_wildRelator, hFσ, hFτ, map_one] at hr
      change wildRelator p h (s σ) (s τ) (F ψ x₀.val) (F ψ x₁.val) = 1 at hr
      rw [hF_ker ψ x₀, hF_ker ψ x₁] at hr
      exact hr
    have hAve : angleWord p h (i v) (s τ) = s σ * i v * (s σ)⁻¹ :=
      angleWord_eq_conj_of_wildRelator p h (s σ) (s τ) (i v) (i w) hPow hComm hr
    let e := orderOf τ
    have hpe : ¬ p ∣ e :=
      (Fact.out : p.Prime).coprime_iff_not_dvd.mp
        (orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) hTame).symm
    have heτ : τ ^ e = 1 := pow_orderOf_eq_one τ
    have heh : h ^ e = 1 := by
      rw [← hχτ]
      change χ τ ^ e = 1
      rw [← map_pow, heτ, map_one]
    let red : ℤ_[p] →+* R := PadicInt.toZModPow 1
    let u := (isUnit_padic_natCast p e hpe).unit
    have hu : (↑u⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
      (congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (isUnit_padic_natCast p e hpe).unit_spec.symm).trans
        (Units.inv_mul u)
    let k := red (↑u⁻¹ : ℤ_[p])
    have hk : k * (e : R) = 1 := by
      change red (↑u⁻¹ : ℤ_[p]) * (e : R) = 1
      rw [← map_natCast red, ← map_mul, hu, map_one]
    let avg := weightedInertiaAverage ρ (red (↑h⁻¹ : ℤ_[p])) τ e k v.toAdd
    have hNorm : angleWord p h (i v) (s τ) = i (Multiplicative.ofAdd avg) :=
      angleWord_eq_weightedInertiaAverage p 1 ρ h τ v.toAdd e (orderOf_pos τ) hpe heτ hh heh
    have hConj : i (Multiplicative.ofAdd (ρ σ v.toAdd)) = s σ * i v * (s σ)⁻¹ := by
      rw [← map_inv]
      exact SemidirectProduct.inl_aut σ v
    have hLinear : avg = ρ σ v.toAdd :=
      congrArg (fun g : E => g.left.toAdd) (hNorm.symm.trans (hAve.trans hConj.symm))
    exact eigenvalues_of_average_eq_translation p h κ χ hχσ hχτ hh
      v.toAdd k hk hLinear hκ δ
  intro ψ φ hψφ
  have hFirst : (ψ.val x₀ 1).toAdd = (φ.val x₀ 1).toAdd := congrArg Prod.fst hψφ
  have hZero : ψ.val x₀ = φ.val x₀ := by
    funext δ
    apply Multiplicative.toAdd.injective
    rw [hLine ψ δ, hLine φ δ, hFirst]
  have hOne : ψ.val x₁ = φ.val x₁ := by
    funext δ
    apply Multiplicative.toAdd.injective
    exact congrFun (congrArg Prod.snd hψφ) δ
  have hZero' : c ψ x₀ = c φ x₀ := hZero
  have hOne' : c ψ x₁ = c φ x₁ := hOne
  have hF : F ψ = F φ := by
    apply hom_ext p h
    intro g
    cases g
    · rw [hFσ, hFσ]
    · rw [hFτ, hFτ]
    · change F ψ x₀.val = F φ x₀.val
      rw [hF_ker, hF_ker, hZero']
    · change F ψ x₁.val = F φ x₁.val
      rw [hF_ker, hF_ker, hOne']
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro z
  have hz := DFunLike.congr_fun hF z.val
  rw [hF_ker, hF_ker] at hz
  exact congrArg (fun g : E => g.left) hz

/-- The regular wild character space has one scalar coordinate and one regular coordinate. -/
theorem card_wildRightTranslationCharacters (hp : 2 < p)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (hκ : Function.Surjective κ)
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let P := (tameProjection p h).toMonoidHom.ker
    Nat.card {ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ 1))) //
      ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
        ψ (tameAction p h t x) δ = ψ x (δ * κ t)} = p ^ (Nat.card Δ + 1) := by
  intro P
  let R := ZMod (p ^ 1)
  let W := {ψ : P →ₜ* (Δ → Multiplicative R) //
      ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
        ψ (tameAction p h t x) δ = ψ x (δ * κ t)}
  let x₀ : P := ⟨generator p h .wildZero, MonoidHom.mem_ker.mpr (tameProjection_wildZero p h)⟩
  let x₁ : P := ⟨generator p h .wildOne, MonoidHom.mem_ker.mpr (tameProjection_wildOne p h)⟩
  let ev (ψ : W) : R × (Δ → R) := ((ψ.val x₀ 1).toAdd, fun δ => (ψ.val x₁ δ).toAdd)
  have hi : Function.Injective ev :=
    wildRightTranslationCoordinates_injective p h hp κ hκ χ hχσ hχτ hh
  have hs : Function.Surjective ev := by
    rintro ⟨b, a⟩
    obtain ⟨ψ, y₀, y₁, hy₀, hy₁, hψ, h₀, h₁⟩ :=
      exists_equivariant_wild_character p h hp κ hκ χ hχσ hχτ hh b a
    have hx₀ : y₀ = x₀ := Subtype.ext hy₀
    have hx₁ : y₁ = x₁ := Subtype.ext hy₁
    refine ⟨⟨ψ, hψ⟩, Prod.ext ?_ ?_⟩
    · change (ψ x₀ 1).toAdd = b
      rw [← hx₀, h₀, map_one χ, Units.val_one, map_one, mul_one]
    · funext δ
      change (ψ x₁ δ).toAdd = a δ
      rw [← hx₁, h₁]
  calc
    Nat.card W = Nat.card (R × (Δ → R)) := Nat.card_congr (Equiv.ofBijective ev ⟨hi, hs⟩)
    _ = p ^ (Nat.card Δ + 1) := by
      have hR : Nat.card R = p := (Nat.card_zmod (p ^ 1)).trans (pow_one p)
      rw [Nat.card_prod, Nat.card_fun, hR, pow_succ' p (Nat.card Δ)]

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Generation

/-- For the full finite-extension presentation, one scalar coordinate and all `n`
regular profiles determine the integral equivariant character of its actual wild kernel. -/
theorem integral_wildRightTranslationCoordinates_injective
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
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ s)) ^ j) :
    let P := (tameProjection p f n s g β a b hf).toMonoidHom.ker
    let x (i : Fin (n + 1)) : P := ⟨generator p f n s g β a b (Sum.inr i),
      MonoidHom.mem_ker.mpr (tameProjection_wild p f n s g β a b hf i)⟩
    Function.Injective (fun ψ : {ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ s))) //
        ∀ (t : TamePresentation.Carrier (p ^ f)) (y : P) (δ : Δ),
          ψ (MulAut.conjNormal (tameSection p f n s g β a b t) y) δ = ψ y (δ * κ t)} =>
      ((ψ.val (x 0) 1).toAdd, fun (i : Fin n) δ => (ψ.val (x i.succ) δ).toAdd)) := by
  intro P x
  let R := ZMod (p ^ s)
  let B := Δ → R
  let A := Multiplicative B
  let π := tameProjection p f n s g β a b hf
  let j := tameSection p f n s g β a b
  let ρT : TamePresentation.Carrier (p ^ f) →* MulAut P :=
    (MulAut.conjNormal : Carrier p f n s g β a b →* MulAut P).comp j.toMonoidHom
  let W := {ψ : P →ₜ* (Δ → Multiplicative R) //
      ∀ (t : TamePresentation.Carrier (p ^ f)) (y : P) (δ : Δ),
        ψ (ρT t y) δ = ψ y (δ * κ t)}
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let inl : A →* E := SemidirectProduct.inl
  let inr : Δ →* E := SemidirectProduct.inr
  let c (ψ : W) : P →ₜ* A := ψ.val
  have hSplit : π.toMonoidHom.comp j.toMonoidHom =
      MonoidHom.id (TamePresentation.Carrier (p ^ f)) :=
    congrArg ContinuousMonoidHom.toMonoidHom (tameProjection_comp_tameSection p f n s g β a b hf)
  let m := splitKernelSemidirectMulEquiv π.toMonoidHom j.toMonoidHom hSplit
  have hj (t : TamePresentation.Carrier (p ^ f)) : π (j t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p f n s g β a b hf) t
  let kernelPart (y : Carrier p f n s g β a b) : P :=
    ⟨y * (j (π y))⁻¹, MonoidHom.mem_ker.mpr (by
      change π (y * (j (π y))⁻¹) = 1
      rw [map_mul, map_inv, hj, mul_inv_cancel])⟩
  have hn : Continuous kernelPart :=
    (continuous_id.mul (j.continuous_toFun.comp π.continuous_toFun).inv).subtype_mk _
  have hn_ker (z : P) : kernelPart z.val = z := Subtype.ext (by
    change z.val * (j (π z.val))⁻¹ = z.val
    rw [show π z.val = 1 from MonoidHom.mem_ker.mp z.property, map_one, inv_one, mul_one])
  have hn_section (t : TamePresentation.Carrier (p ^ f)) : kernelPart (j t) = 1 :=
    Subtype.ext (by
      change j t * (j (π (j t)))⁻¹ = 1
      rw [hj, mul_inv_cancel])
  have hm (y : Carrier p f n s g β a b) : m.symm y = ⟨kernelPart y, π y⟩ := by
    apply m.injective
    rw [m.apply_symm_apply]
    change y = (y * (j (π y))⁻¹) * j (π y)
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hAction (ψ : W) (t : TamePresentation.Carrier (p ^ f)) :
      (inl.comp (c ψ).toMonoidHom).comp (ρT t).toMonoidHom =
        (MulAut.conj (inr (κ t))).toMonoidHom.comp (inl.comp (c ψ).toMonoidHom) := by
    apply MonoidHom.ext
    intro z
    change inl (c ψ (ρT t z)) = inr (κ t) * inl (c ψ z) * (inr (κ t))⁻¹
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg inl
    apply Multiplicative.toAdd.injective
    funext δ
    exact congrArg Multiplicative.toAdd (ψ.property t z δ)
  let L (ψ : W) := SemidirectProduct.lift (inl.comp (c ψ).toMonoidHom)
    (inr.comp κ.toMonoidHom) (hAction ψ)
  have hL (ψ : W) (y : Carrier p f n s g β a b) :
      L ψ (m.symm y) = inl (c ψ (kernelPart y)) * inr (κ (π y)) := by
    rw [hm]
    rfl
  let F (ψ : W) : Carrier p f n s g β a b →ₜ* E :=
    { toMonoidHom := (L ψ).comp m.symm.toMonoidHom
      continuous_toFun := by
        change Continuous (fun y => L ψ (m.symm y))
        simp only [hL]
        exact (continuous_of_discreteTopology.comp ((c ψ).continuous_toFun.comp hn)).mul
          (continuous_of_discreteTopology.comp (κ.continuous_toFun.comp π.continuous_toFun)) }
  have hF_ker (ψ : W) (z : P) : F ψ z.val = inl (c ψ z) := by
    change L ψ (m.symm z.val) = _
    rw [hL, hn_ker, show π z.val = 1 from MonoidHom.mem_ker.mp z.property,
      map_one, map_one, mul_one]
  have hF_section (ψ : W) (t : TamePresentation.Carrier (p ^ f)) : F ψ (j t) = inr (κ t) := by
    change L ψ (m.symm (j t)) = _
    rw [hL, hn_section, map_one, map_one, one_mul, hj]
  let σ := κ (TamePresentation.sigma (p ^ f))
  let τ := κ (TamePresentation.tau (p ^ f))
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change κ (TamePresentation.sigma (p ^ f)) * κ (TamePresentation.tau (p ^ f)) *
      (κ (TamePresentation.sigma (p ^ f)))⁻¹ = κ (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hFσ (ψ : W) : F ψ (generator p f n s g β a b (.inl .frobenius)) = inr σ := by
    rw [← tameSection_frobenius p f n s g β a b]
    exact hF_section ψ _
  have hFτ (ψ : W) : F ψ (generator p f n s g β a b (.inl .inertia)) = inr τ := by
    rw [← tameSection_inertia p f n s g β a b]
    exact hF_section ψ _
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
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans (Units.inv_mul eu.unit)
    change PadicInt.toZModPow s (↑eu.unit⁻¹ : ℤ_[p]) *
      (orderOf τ : ZMod (p ^ s)) = 1
    rw [← map_natCast (PadicInt.toZModPow s), ← map_mul, hu, map_one]
  have hLine (ψ : W) (δ : Δ) : (ψ.val (x 0) δ).toAdd = (χ δ : R) * (ψ.val (x 0) 1).toAdd := by
    let z (i : ℕ) : B := if hi : i < n + 1 then (c ψ (x ⟨i, hi⟩)).toAdd else 0
    have hZero : z 0 = (c ψ (x 0)).toAdd := by
      dsimp only [z]
      rw [dite_eq_left (Nat.zero_lt_succ n)]
      rfl
    have hSeq : (fun i => F ψ (wildSequence n (generator p f n s g β a b) i)) =
        fun i => inl (Multiplicative.ofAdd (z i)) := by
      funext i
      unfold wildSequence z
      split_ifs with hi
      · exact hF_ker ψ (x ⟨i, hi⟩)
      · rw [map_one, ofAdd_zero, map_one]
    have hr := congrArg (F ψ) (wild_relation p f n s g β a b)
    rw [map_wildRelator, hFσ, hFτ, hSeq, map_one,
      wildRelator_eq_inl_weightedInertiaAverage p s ρ hp f n s g β a b σ τ hTame
        z cτ hβ (orderOf τ) (orderOf_pos τ) hpe (pow_orderOf_eq_one τ) hcm hce] at hr
    have hv := congrArg (fun y : E => y.left.toAdd) hr
    change PadicInt.toZModPow s (g : ℤ_[p]) •
        weightedInertiaAverage ρ cτ τ (orderOf τ) invE (z 0) -
        ρ σ (z 0) + (p ^ s) • z 1 = 0 at hv
    rw [hZero, ← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, add_zero] at hv
    have hLinear : (χ σ : R) •
        weightedInertiaAverage ρ cτ τ (orderOf τ) invE (c ψ (x 0)).toAdd =
          ρ σ (c ψ (x 0)).toAdd := by
      rw [show (χ σ : R) = PadicInt.toZModPow s (g : ℤ_[p]) from hχσ]
      exact sub_eq_zero.mp hv
    exact Model.eigenvalues_of_scaled_average_eq_translation (p ^ f) κ χ
      (c ψ (x 0)).toAdd invE hE hLinear hκ δ
  intro ψ φ hψφ
  have hFirst : (ψ.val (x 0) 1).toAdd = (φ.val (x 0) 1).toAdd := congrArg Prod.fst hψφ
  have hZero : ψ.val (x 0) = φ.val (x 0) := by
    funext δ
    apply Multiplicative.toAdd.injective
    rw [hLine ψ δ, hLine φ δ, hFirst]
  have hSucc (i : Fin n) : ψ.val (x i.succ) = φ.val (x i.succ) := by
    funext δ
    apply Multiplicative.toAdd.injective
    exact congrFun (congrFun (congrArg Prod.snd hψφ) i) δ
  have hWild (i : Fin (n + 1)) : c ψ (x i) = c φ (x i) :=
    Fin.cases hZero hSucc i
  have hF : F ψ = F φ := by
    apply hom_ext p f n s g β a b
    intro i
    cases i with
    | inl t =>
        cases t with
        | frobenius => rw [hFσ, hFσ]
        | inertia => rw [hFτ, hFτ]
    | inr i =>
        change F ψ (x i).val = F φ (x i).val
        rw [hF_ker, hF_ker, hWild]
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro z
  have hz := DFunLike.congr_fun hF z.val
  rw [hF_ker, hF_ker] at hz
  exact congrArg (fun y : E => y.left) hz

/-- The full model has exactly one integral cyclotomic coordinate and `n` integral
regular coordinates on its wild kernel, with the original tame conjugation action. -/
theorem card_integral_wildRightTranslationCharacters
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
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ s)) ^ j) :
    let P := (tameProjection p f n s g β a b hf).toMonoidHom.ker
    Nat.card {ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ s))) //
      ∀ (t : TamePresentation.Carrier (p ^ f)) (y : P) (δ : Δ),
        ψ (MulAut.conjNormal (tameSection p f n s g β a b t) y) δ = ψ y (δ * κ t)} =
      (p ^ s) ^ (n * Nat.card Δ + 1) := by
  intro P
  let R := ZMod (p ^ s)
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let W := {ψ : P →ₜ* (Δ → Multiplicative R) //
      ∀ (t : TamePresentation.Carrier (p ^ f)) (y : P) (δ : Δ),
        ψ (MulAut.conjNormal (tameSection p f n s g β a b t) y) δ = ψ y (δ * κ t)}
  let x (i : Fin (n + 1)) : P := ⟨generator p f n s g β a b (.inr i),
    MonoidHom.mem_ker.mpr (tameProjection_wild p f n s g β a b hf i)⟩
  let ev (ψ : W) : R × (Fin n → Δ → R) :=
    ((ψ.val (x 0) 1).toAdd, fun i δ => (ψ.val (x i.succ) δ).toAdd)
  have hi : Function.Injective ev :=
    integral_wildRightTranslationCoordinates_injective p hp f n s hf g β a b κ hκ χ hχσ hχτ hβ
  have hs : Function.Surjective ev := by
    rintro ⟨c₀, v⟩
    obtain ⟨ψ, y, hy, hψ, h₀, hV⟩ :=
      exists_equivariant_integral_wild_character p hp f n s hf g β a b κ hκ χ hχσ hχτ hβ c₀ v
    have hx (i : Fin (n + 1)) : y i = x i := Subtype.ext (hy i)
    refine ⟨⟨ψ, hψ⟩, Prod.ext ?_ ?_⟩
    · change (ψ (x 0) 1).toAdd = c₀
      rw [← hx, h₀, map_one χ, Units.val_one, mul_one]
    · funext i δ
      change (ψ (x i.succ) δ).toAdd = v i δ
      rw [← hx, hV]
  calc
    Nat.card W = Nat.card (R × (Fin n → Δ → R)) :=
      Nat.card_congr (Equiv.ofBijective ev ⟨hi, hs⟩)
    _ = (p ^ s) ^ (n * Nat.card Δ + 1) := by
      have hR : Nat.card R = p ^ s := Nat.card_zmod (p ^ s)
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, hR, ← pow_mul,
        Nat.mul_comm (Nat.card Δ) n, pow_succ']

end JannsenWingberg.FiniteExtensionModel
