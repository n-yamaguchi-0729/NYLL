/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
public import Nyll.JannsenWingberg.Tame.TameFiniteStages

/-!
# The cyclotomic character of a cofinal model subgroup

The model relator gives a genuine mod-`p^s` character on the inverse image of
the kernel of a finite tame quotient. The character sends the first wild
generator to one in additive coordinates and the second to zero. Conjugation
by the marked tame section acts by the reduced cyclotomic character.
-/

@[expose] public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- Realize the cyclotomic wild coordinate with arbitrary prime-power coefficients.
The finite tame character takes the prescribed Teichmüller value on inertia and
is trivial on marked Frobenius. -/
theorem exists_cofinal_cyclotomic_character_mod_pow (s : ℕ)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1) :
    let K := (κ.comp (tameProjection p h)).toMonoidHom.ker
    ∃ (a : K →ₜ* Multiplicative (ZMod (p ^ s))) (x₀ x₁ : K),
      x₀.val = generator p h .wildZero ∧ x₁.val = generator p h .wildOne ∧
      (a x₀).toAdd = 1 ∧ (a x₁).toAdd = 0 ∧
      (∀ (t : TamePresentation.Carrier p) (x : K),
        (a (MulAut.conjNormal (tameSection p h t) x)).toAdd =
          PadicInt.toZModPow s (↑(χ (κ t)) : ℤ_[p]) * (a x).toAdd) ∧
      ∀ (t : TamePresentation.Carrier p) (x : K), (x : Carrier p h) = tameSection p h t →
        a x = 1 := by
  intro K
  have : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ s)
  let A := Multiplicative R
  let red : ℤ_[p] →+* R := PadicInt.toZModPow s
  let χR : Δ →* Rˣ := (Units.map red.toMonoidHom).comp χ
  let ρ : Δ →* R ≃ₗ[R] R := (Units.mulLeftLinearEquiv R R).comp χR
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let σ := κ (TamePresentation.sigma p)
  let τ := κ (TamePresentation.tau p)
  let e := orderOf τ
  have he : 0 < e := orderOf_pos τ
  have hpe : ¬ p ∣ e :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (orderOf_map_coprime_of_tame_relation κ.toMonoidHom (TamePresentation.relation p)).symm
  have heτ : τ ^ e = 1 := pow_orderOf_eq_one τ
  have heh : h ^ e = 1 := by
    rw [← hχτ]
    change χ τ ^ e = 1
    rw [← map_pow, heτ, map_one]
  let x : E := SemidirectProduct.inl (Multiplicative.ofAdd (1 : R))
  let inr : Δ →* E := SemidirectProduct.inr
  have hAngle : angleWord p h x (inr τ) = x := by
    rw [angleWord_eq_weightedInertiaAverage p s ρ h τ 1 e he hpe heτ hh heh]
    apply congrArg (fun a : R => (SemidirectProduct.inl (Multiplicative.ofAdd a) : E))
    have hinv : red (↑(h⁻¹) : ℤ_[p]) * red (↑h : ℤ_[p]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    let u := (isUnit_padic_natCast p e hpe).unit
    have hu : (↑u⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
      (congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (isUnit_padic_natCast p e hpe).unit_spec.symm).trans
        (Units.inv_mul u)
    have hOrder : red (↑u⁻¹ : ℤ_[p]) * (e : R) = 1 := by
      rw [← map_natCast red, ← map_mul, hu, map_one]
    have hEig : ρ τ (1 : R) = red (↑h : ℤ_[p]) • (1 : R) := by
      change red (↑(χ (κ (TamePresentation.tau p))) : ℤ_[p]) * 1 =
        red (↑h : ℤ_[p]) * 1
      rw [hχτ]
    exact weightedInertiaAverage_eq_self ρ _ _ τ e _ 1 hinv hOrder hEig
  have hConj : inr σ * x * (inr σ)⁻¹ = x := by
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg (fun a : R => (SemidirectProduct.inl (Multiplicative.ofAdd a) : E))
    change red (↑(χ (κ (TamePresentation.sigma p))) : ℤ_[p]) * 1 = 1
    rw [hχσ, Units.val_one, map_one, one_mul]
  let g : Generator → E
    | .frobenius => inr σ
    | .inertia => inr τ
    | .wildZero => x
    | .wildOne => 1
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    apply (TamePresentation.relator_eq_one_iff p _ _).2
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow]
    apply congrArg inr
    change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hr : wildRelator p h (g .frobenius) (g .inertia) (g .wildZero) (g .wildOne) = 1 := by
    change wildRelator p h (inr σ) (inr τ) x 1 = 1
    simp only [wildRelator, hAngle, hConj, one_pow, one_mul, mul_one, inv_one, mul_inv_cancel,
      inv_mul_cancel]
  let N := closedNormalClosure (insert (g .wildZero) (Set.singleton (g .wildOne)))
  let π : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hN : N ≤ π.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal
    · exact π.isClosed_ker
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · apply MonoidHom.mem_ker.mpr
        change x.right = 1
        rfl
      · rcases Set.mem_singleton_iff.mp hz with rfl
        exact MonoidHom.mem_ker.mpr (map_one π)
  have hP : IsPGroup p N := by
    intro z
    use s
    apply Subtype.ext
    change z.val ^ (p ^ s) = 1
    have hz := MonoidHom.mem_ker.mp (hN z.property)
    have hzinl : z.val = (SemidirectProduct.inl z.val.left : E) :=
      SemidirectProduct.ext rfl hz
    rw [hzinl, ← map_pow]
    change SemidirectProduct.inl
      (Multiplicative.ofAdd ((p ^ s) • z.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    exact ⟨inferInstance, hP.to_quotient (U : Subgroup N)⟩
  let F := lift p h g ht hr hw
  have hF (i : Generator) : F (generator p h i) = g i :=
    lift_generator p h g ht hr hw i
  have hMark : π.comp F = κ.comp (tameProjection p h) := by
    apply hom_ext p h
    intro i
    change π (F (generator p h i)) = κ (tameProjection p h (generator p h i))
    rw [hF]
    cases i
    · exact congrArg κ (tameProjection_frobenius p h).symm
    · exact congrArg κ (tameProjection_inertia p h).symm
    · rw [tameProjection_wildZero, map_one]
      rfl
    · rw [tameProjection_wildOne]
      change π 1 = κ 1
      rw [map_one, map_one]
  let ι : Δ →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (tameSection p h) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (tameSection p h (TamePresentation.sigma p)) = inr σ
      rw [tameSection_frobenius, hF]
    · change F (tameSection p h (TamePresentation.tau p)) = inr τ
      rw [tameSection_inertia, hF]
  have hRight (z : K) : (F z.val).right = 1 := by
    change (π.comp F) z.val = 1
    rw [hMark]
    exact MonoidHom.mem_ker.mp z.property
  let a : K →ₜ* A :=
    { toFun := fun z => (F z.val).left
      continuous_toFun := by
        have hleft : Continuous (SemidirectProduct.left : E → A) :=
          continuous_of_discreteTopology
        exact hleft.comp (F.continuous_toFun.comp continuous_subtypeVal)
      map_one' := by
        change (F 1).left = 1
        rw [map_one, SemidirectProduct.one_left]
      map_mul' z w := by
        change (F (z.val * w.val)).left = (F z.val).left * (F w.val).left
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply] }
  let x₀ : K := ⟨generator p h .wildZero, MonoidHom.mem_ker.mpr (by
    change κ (tameProjection p h _) = 1
    rw [tameProjection_wildZero, map_one])⟩
  let x₁ : K := ⟨generator p h .wildOne, MonoidHom.mem_ker.mpr (by
    change κ (tameProjection p h _) = 1
    rw [tameProjection_wildOne, map_one])⟩
  refine ⟨a, x₀, x₁, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change (F (generator p h .wildZero)).left.toAdd = 1
    rw [hF]
    rfl
  · change (F (generator p h .wildOne)).left.toAdd = 0
    rw [hF]
    rfl
  · intro t z
    have hsection := DFunLike.congr_fun hSection t
    change F (tameSection p h t) = inr (κ t) at hsection
    have hz : F z.val = (SemidirectProduct.inl (F z.val).left : E) :=
      SemidirectProduct.ext rfl (hRight z)
    change (F (tameSection p h t * z.val * (tameSection p h t)⁻¹)).left.toAdd =
      red (↑(χ (κ t)) : ℤ_[p]) * (F z.val).left.toAdd
    rw [map_mul, map_mul, map_inv, hsection, hz, ← map_inv, ← SemidirectProduct.inl_aut]
    rfl
  · intro t z hz
    have ht : F (tameSection p h t) = inr (κ t) := DFunLike.congr_fun hSection t
    change (F z.val).left = 1
    rw [hz, ht]
    rfl

/-- The mod-`p` cyclotomic wild coordinate on a cofinal model subgroup. -/
theorem exists_cofinal_cyclotomic_character
    (κ : TamePresentation.Carrier p →ₜ* Δ) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1) :
    let K := (κ.comp (tameProjection p h)).toMonoidHom.ker
    ∃ (a : K →ₜ* Multiplicative (ZMod (p ^ 1))) (x₀ x₁ : K),
      x₀.val = generator p h .wildZero ∧ x₁.val = generator p h .wildOne ∧
      (a x₀).toAdd = 1 ∧ (a x₁).toAdd = 0 ∧
      ∀ (t : TamePresentation.Carrier p) (x : K),
        (a (MulAut.conjNormal (tameSection p h t) x)).toAdd =
          PadicInt.toZModPow 1 (↑(χ (κ t)) : ℤ_[p]) * (a x).toAdd := by
  obtain ⟨a, x₀, x₁, h₀, h₁, ha₀, ha₁, hequiv, _⟩ :=
    exists_cofinal_cyclotomic_character_mod_pow p h 1 κ χ hχσ hχτ hh
  exact ⟨a, x₀, x₁, h₀, h₁, ha₀, ha₁, hequiv⟩

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

/-- The original Frobenius and Teichmüller scalars define a genuine character at
every coefficient depth. One factorial stage carries both this character and the
prescribed finite tame quotient, with the exact original inertia coefficients. -/
theorem exists_cofinal_cyclotomic_stage
    (p : ℕ) [Fact p.Prime] (f k M : ℕ) (hf : 0 < f) (hM : 0 < M)
    (g h : ℤ_[p]ˣ) (hh : h ^ (p - 1) = 1)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ)
    (hβ : ∀ j : ℕ, β (TamePresentation.tau (p ^ f) ^ j) = (h⁻¹) ^ j)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) :
    ∃ m : ℕ, Finite (TamePresentation.Stage (p ^ f) M m) ∧
      ∃ (ρ : TamePresentation.Stage (p ^ f) M m →ₜ* Δ)
        (χ : TamePresentation.Stage (p ^ f) M m →ₜ* (ZMod (p ^ k))ˣ),
        ρ.comp (TamePresentation.stageProjection (p ^ f) M m) = κ ∧
        χ (TamePresentation.stageProjection (p ^ f) M m
          (TamePresentation.sigma (p ^ f))) =
            Units.map (PadicInt.toZModPow k).toMonoidHom g ∧
        χ (TamePresentation.stageProjection (p ^ f) M m
          (TamePresentation.tau (p ^ f))) =
            Units.map (PadicInt.toZModPow k).toMonoidHom h ∧
        χ (TamePresentation.stageProjection (p ^ f) M m
          (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1 ∧
        ∀ j : ℕ, PadicInt.toZModPow k
          (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
            (↑((χ (TamePresentation.stageProjection (p ^ f) M m
              (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j := by
  let hp : p.Prime := Fact.out
  let : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let red : ℤ_[p]ˣ →* (ZMod (p ^ k))ˣ :=
    Units.map (PadicInt.toZModPow k).toMonoidHom
  have hdiv : p - 1 ∣ p ^ f - 1 := by
    simpa only [pow_one] using
      ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt).2 (one_dvd f))
  obtain ⟨c, hc⟩ := hdiv
  have hpow : h ^ (p ^ f) = h := by
    calc
      h ^ (p ^ f) = h ^ (p ^ f - 1) * h := by
        rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos f)]
      _ = h := by rw [hc, pow_mul, hh, one_pow, one_mul]
  have hrel : red g * red h * (red g)⁻¹ = red h ^ (p ^ f) := by
    rw [mul_comm (red g) (red h), mul_assoc, mul_inv_cancel, mul_one, ← map_pow, hpow]
  let χT := TamePresentation.lift (p ^ f) (red g) (red h) hrel
  obtain ⟨m, θ, hθ⟩ := TamePresentation.exists_factor_through_stage
    (pow_pos hp.pos f) M (κ.prod χT)
  let ρ := (ContinuousMonoidHom.fst Δ (ZMod (p ^ k))ˣ).comp θ
  let χ := (ContinuousMonoidHom.snd Δ (ZMod (p ^ k))ˣ).comp θ
  have hχ (t : TamePresentation.Carrier (p ^ f)) :
      χ (TamePresentation.stageProjection (p ^ f) M m t) = χT t :=
    congrArg Prod.snd (DFunLike.congr_fun hθ t)
  have hτ : χ (TamePresentation.stageProjection (p ^ f) M m
      (TamePresentation.tau (p ^ f))) = red h :=
    (hχ _).trans (TamePresentation.lift_tau _ _ _ _)
  refine ⟨m, TamePresentation.stage_finite (Nat.one_lt_pow hf.ne' hp.one_lt) hM m,
    ρ, χ, ?_, ?_, hτ, ?_, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro t
    exact congrArg Prod.fst (DFunLike.congr_fun hθ t)
  · exact (hχ _).trans (TamePresentation.lift_sigma _ _ _ _)
  · rw [hτ, ← map_pow, hh, map_one]
  · intro j
    rw [hβ j, Units.val_pow_eq_pow_val, map_pow, hτ]
    rfl

/-- The cyclotomic coordinate of the full presentation has characters at every
coefficient depth, independently of the depth of its relator. All other wild
generators are killed and the original tame section gives the cyclotomic action. -/
theorem exists_cofinal_cyclotomic_character_mod_pow
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (χ : Δ →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j) :
    let K := (κ.comp (tameProjection p f n depth g β a b hf)).toMonoidHom.ker
    ∃ (c : K →ₜ* Multiplicative (ZMod (p ^ k))) (x : Fin (n + 1) → K),
      (∀ i, (x i).val = generator p f n depth g β a b (Sum.inr i)) ∧
      (c (x 0)).toAdd = 1 ∧ (∀ i : Fin n, (c (x i.succ)).toAdd = 0) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (y : K),
        (c (MulAut.conjNormal (tameSection p f n depth g β a b t) y)).toAdd =
          (χ (κ t) : ZMod (p ^ k)) * (c y).toAdd) ∧
      ∀ (t : TamePresentation.Carrier (p ^ f)) (y : K),
        y.val = tameSection p f n depth g β a b t → c y = 1 := by
  classical
  intro K
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ k)
  let A := Multiplicative R
  let ρ : Δ →* R ≃ₗ[R] R := (Units.mulLeftLinearEquiv R R).comp χ
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let σ := κ (TamePresentation.sigma (p ^ f))
  let τ := κ (TamePresentation.tau (p ^ f))
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : A →* E := SemidirectProduct.inl
  let π : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let z (i : Fin (n + 1)) : R := if i.val = 0 then 1 else 0
  let zN (i : ℕ) : R := if hi : i < n + 1 then z ⟨i, hi⟩ else 0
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
  let invE : R := PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p])
  have hE : invE * (orderOf τ : R) = 1 := by
    have hu : (↑eu.unit⁻¹ : ℤ_[p]) * (orderOf τ : ℤ_[p]) = 1 :=
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans (Units.inv_mul eu.unit)
    change PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p]) *
      (orderOf τ : ZMod (p ^ k)) = 1
    rw [← map_natCast (PadicInt.toZModPow k), ← map_mul, hu, map_one]
  have hNorm : weightedInertiaAverage ρ cτ τ (orderOf τ) invE 1 = 1 :=
    weightedInertiaAverage_eq_self ρ cτ (χ τ : R) τ (orderOf τ) invE 1
      (Units.inv_mul (χ τ)) hE rfl
  have hZero : zN 0 = 1 := by
    dsimp only [zN]
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    exact ite_eq_left rfl
  have hOne : zN 1 = 0 := by
    dsimp only [zN]
    split_ifs with hi
    · exact ite_eq_right Nat.one_ne_zero
    · rfl
  have hSeq : wildSequence n w = fun i => inl (Multiplicative.ofAdd (zN i)) := by
    funext i
    unfold wildSequence zN
    split_ifs <;> rfl
  have ht : TamePresentation.relator (p ^ f) (w (.inl .frobenius))
      (w (.inl .inertia)) = 1 := by
    apply (TamePresentation.relator_eq_one_iff (p ^ f) _ _).mpr
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hTame]
  have hr : wildRelator p f n depth g β a b (w (.inl .frobenius))
      (w (.inl .inertia)) (wildSequence n w) = 1 := by
    rw [hSeq]
    change wildRelator p f n depth g β a b (inr σ) (inr τ)
      (fun i => inl (Multiplicative.ofAdd (zN i))) = 1
    rw [wildRelator_eq_inl_weightedInertiaAverage p k ρ hp f n depth g β a b σ τ hTame
      zN cτ hβ (orderOf τ) (orderOf_pos τ) hpe (pow_orderOf_eq_one τ) hcm hce]
    change inl (Multiplicative.ofAdd
      (PadicInt.toZModPow k (g : ℤ_[p]) •
        weightedInertiaAverage ρ cτ τ (orderOf τ) invE (zN 0) -
        ρ σ (zN 0) + (p ^ depth) • zN 1)) = 1
    rw [hZero, hOne, hNorm, smul_zero, add_zero]
    have hσ : ρ σ (1 : R) = PadicInt.toZModPow k (g : ℤ_[p]) • (1 : R) :=
      congrArg (fun c : R => c * 1) hχσ
    rw [hσ, sub_self, ofAdd_zero, map_one]
  let N := closedNormalClosure (Set.range (fun i : Fin (n + 1) => w (.inr i)))
  have hN : N ≤ π.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal
    · exact π.isClosed_ker
    · rintro _ ⟨i, rfl⟩
      exact MonoidHom.mem_ker.mpr rfl
  have hP : IsPGroup p N := by
    intro y
    refine ⟨k, ?_⟩
    apply Subtype.ext
    have hy := MonoidHom.mem_ker.mp (hN y.property)
    have hInl : y.val = inl y.val.left := SemidirectProduct.ext rfl hy
    change y.val ^ (p ^ k) = 1
    rw [hInl, ← map_pow]
    change inl (Multiplicative.ofAdd ((p ^ k) • y.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    exact ⟨inferInstance, hP.to_quotient (U : Subgroup N)⟩
  let F := lift p f n depth g β a b w ht hr hw
  have hF (i : Generator n) : F (generator p f n depth g β a b i) = w i :=
    lift_generator p f n depth g β a b w ht hr hw i
  have hMark : π.comp F = κ.comp (tameProjection p f n depth g β a b hf) := by
    apply hom_ext p f n depth g β a b
    intro i
    change π (F (generator p f n depth g β a b i)) =
      κ (tameProjection p f n depth g β a b hf (generator p f n depth g β a b i))
    rw [hF]
    cases i with
    | inl t =>
        cases t with
        | frobenius => exact congrArg κ (tameProjection_frobenius p f n depth g β a b hf).symm
        | inertia => exact congrArg κ (tameProjection_inertia p f n depth g β a b hf).symm
    | inr i => rw [tameProjection_wild, map_one]; rfl
  let ι : Δ →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (tameSection p f n depth g β a b) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (tameSection p f n depth g β a b (TamePresentation.sigma (p ^ f))) = inr σ
      rw [tameSection_frobenius, hF]
    · change F (tameSection p f n depth g β a b (TamePresentation.tau (p ^ f))) = inr τ
      rw [tameSection_inertia, hF]
  have hSection_apply (t : TamePresentation.Carrier (p ^ f)) :
      F (tameSection p f n depth g β a b t) = inr (κ t) := DFunLike.congr_fun hSection t
  have hRight (y : K) : (F y.val).right = 1 := by
    change (π.comp F) y.val = 1
    rw [hMark]
    exact MonoidHom.mem_ker.mp y.property
  let c : K →ₜ* A :=
    { toFun := fun y => (F y.val).left
      continuous_toFun := by
        have hc : Continuous (SemidirectProduct.left : E → A) := continuous_of_discreteTopology
        exact hc.comp (F.continuous_toFun.comp continuous_subtypeVal)
      map_one' := by
        change (F 1).left = 1
        rw [map_one, SemidirectProduct.one_left]
      map_mul' y u := by
        change (F (y.val * u.val)).left = (F y.val).left * (F u.val).left
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply] }
  let x (i : Fin (n + 1)) : K := ⟨generator p f n depth g β a b (.inr i),
    MonoidHom.mem_ker.mpr (by
      change κ (tameProjection p f n depth g β a b hf _) = 1
      rw [tameProjection_wild, map_one])⟩
  have hEval (i : Fin (n + 1)) : (c (x i)).toAdd = z i := by
    change (F (generator p f n depth g β a b (.inr i))).left.toAdd = z i
    rw [hF]
    rfl
  refine ⟨c, x, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [hEval]
    exact ite_eq_left rfl
  · intro i
    rw [hEval]
    exact ite_eq_right (Nat.succ_ne_zero i.val)
  · intro t y
    have hy : F y.val = inl (F y.val).left := SemidirectProduct.ext rfl (hRight y)
    change (F (tameSection p f n depth g β a b t * y.val *
      (tameSection p f n depth g β a b t)⁻¹)).left.toAdd =
        (χ (κ t) : R) * (F y.val).left.toAdd
    rw [map_mul, map_mul, map_inv, hSection_apply, hy, ← map_inv, ← SemidirectProduct.inl_aut]
    rfl
  · intro t y hy
    change (F y.val).left = 1
    rw [hy, hSection_apply]
    rfl

end JannsenWingberg.FiniteExtensionModel
