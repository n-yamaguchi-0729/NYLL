/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelMixedCup

/-! # Orthogonality of the cyclotomic and regular model coordinates -/

public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Presentations ProCGroups.WreathProducts
open ClassFieldTower.Cohomology ClassFieldTower.ProP

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime]

local notation "R[" p "]" => ZMod (p ^ 1)

variable {T Δ : Type*} [Group T] [Group Δ] [Finite T] [Finite Δ]
variable [TopologicalSpace T] [DiscreteTopology T] [MulAction T Δ]
variable {half : R[p]}

local notation "W[" half ", " Δ ", " T "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable [TopologicalSpace W[half, Δ, T]] [Finite W[half, Δ, T]]
  [DiscreteTopology W[half, Δ, T]]

/-- Pure tame lifts, the cyclotomic profile on the first axis, and an arbitrary regular
profile on the second axis kill the actual wild relator. The two wild coordinates
contribute independent factors to the word. -/
theorem wildRelator_cyclotomicRegular_eq_one (hp : 2 < p) (h : ℤ_[p]ˣ)
    (hm : h ^ (p - 1) = 1) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (χ : Δ →* ℤ_[p]ˣ)
    (hσ : χ (κ (q (TamePresentation.sigma p))) = 1)
    (hτ : χ (κ (q (TamePresentation.tau p))) = h)
    (c : R[p]) (b : Δ → R[p]) :
    let a (z : Δ) := PadicInt.toZModPow (p := p) 1 (↑(χ z) : ℤ_[p]) * c
    wildRelator p h (SemidirectProduct.inr (q (TamePresentation.sigma p)) : W[half, Δ, T])
      (SemidirectProduct.inr (q (TamePresentation.tau p)))
      (SemidirectProduct.inl (fun z => ⟨a z, 0, 0⟩))
      (SemidirectProduct.inl (fun z => ⟨0, b z, 0⟩)) = 1 := by
  let red : ℤ_[p] →+* R[p] := PadicInt.toZModPow 1
  let a (z : Δ) := red (↑(χ z) : ℤ_[p]) * c
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  let j : T →* W[half, Δ, T] := SemidirectProduct.inr
  let i : (Δ → Heisenberg half) →* W[half, Δ, T] := SemidirectProduct.inl
  let s : TamePresentation.Carrier p →ₜ* W[half, Δ, T] :=
    (⟨j, continuous_of_discreteTopology⟩ : T →ₜ* W[half, Δ, T]).comp q
  let x₀ := i (fun z => ⟨a z, 0, 0⟩)
  let x₁ := i (fun z => ⟨0, b z, 0⟩)
  let y₀ := i (fun z => ⟨0, a z, 0⟩)
  have hpe : ¬ p ∣ orderOf τ :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (orderOf_map_coprime_of_tame_relation q.toMonoidHom (TamePresentation.relation p)).symm
  have heh : h ^ orderOf τ = 1 := by
    rw [← hτ]
    change χ (κ τ) ^ orderOf τ = 1
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hs' (z : Δ) : a (z * κ σ) = a z := by
    change red (↑(χ (z * κ σ)) : ℤ_[p]) * c = red (↑(χ z) : ℤ_[p]) * c
    rw [map_mul χ, hσ, mul_one]
  have ht' (z : Δ) : a (z * κ τ) = red (↑h : ℤ_[p]) * a z := by
    change red (↑(χ (z * κ τ)) : ℤ_[p]) * c =
      red (↑h : ℤ_[p]) * (red (↑(χ z) : ℤ_[p]) * c)
    rw [map_mul χ, hτ, Units.val_mul, map_mul, mul_assoc, mul_left_comm]
  have hy₀ : wildRelator p h (j σ) (j τ) y₀ 1 = 1 := by
    have hr := wildRelator_cyclotomic_axis (half := half) p κ hTranslate σ τ h a 0
      (orderOf τ) (orderOf_pos _) hpe (pow_orderOf_eq_one _) hm heh hhalf hs' ht'
    change wildRelator p h (j σ) (j τ) y₀ 1 = _ at hr
    rw [hr]
    simp only [Pi.zero_apply, zero_mul, neg_zero]
    rfl
  let firstOfSecond : Heisenberg half →* Heisenberg half :=
    { toFun := fun w => ⟨w.second, 0, 0⟩
      map_one' := rfl
      map_mul' := fun u v => by
        apply Heisenberg.ext
        · rfl
        · change 0 = 0 + 0
          rw [add_zero]
        · change 0 = 0 + 0 + half * (u.second * 0 - 0 * v.second)
          ring }
  let C : W[half, Δ, T] →ₜ* W[half, Δ, T] :=
    ⟨permutationalWreathProductMapLeft firstOfSecond, continuous_of_discreteTopology⟩
  have hCj (t : T) : C (j t) = j t := by
    apply SemidirectProduct.ext
    · funext z
      exact firstOfSecond.map_one
    · rfl
  have hCy₀ : C y₀ = x₀ := rfl
  have hx₀ : wildRelator p h (j σ) (j τ) x₀ 1 = 1 := by
    have ht := congrArg C hy₀
    simpa only [map_wildRelator, hCj, hCy₀, map_one] using ht
  have hx₁ : wildRelator p h (j σ) (j τ) 1 x₁ = 1 :=
    wildRelator_eq_one_of_secondAxis p hp h s b
  have hAngle : angleWord p h 1 (j τ) = 1 := by
    have ht := congrArg s (wildRelator_tame p h)
    rw [wildRelator_one_one, map_angleWord, map_one] at ht
    exact ht
  have hsplit : wildRelator p h (j σ) (j τ) x₀ x₁ =
      wildRelator p h (j σ) (j τ) x₀ 1 * wildRelator p h (j σ) (j τ) 1 x₁ := by
    simp only [wildRelator, hAngle, one_pow, one_mul, mul_one, inv_one, mul_inv_cancel, mul_assoc]
  change wildRelator p h (j σ) (j τ) x₀ x₁ = 1
  rw [hsplit, hx₀, hx₁, one_mul]

omit [Group Δ] [Finite T] [Finite Δ] in
private theorem exists_pureTame_modelHeisenbergLift
    (h : ℤ_[p]ˣ) (q : TamePresentation.Carrier p →ₜ* T)
    (a b : Δ → Heisenberg half)
    (hr : wildRelator p h (SemidirectProduct.inr (q (TamePresentation.sigma p)) : W[half, Δ, T])
      (SemidirectProduct.inr (q (TamePresentation.tau p)))
      (SemidirectProduct.inl a) (SemidirectProduct.inl b) = 1) :
    ∃ Φ : Carrier p h →ₜ* W[half, Δ, T],
      (∀ t, Φ (tameSection p h t) = SemidirectProduct.inr (q t)) ∧
      (∀ u, (Φ u).right = q (tameProjection p h u)) ∧
      Φ (generator p h .wildZero) = SemidirectProduct.inl a ∧
      Φ (generator p h .wildOne) = SemidirectProduct.inl b := by
  let ι : T →ₜ* W[half, Δ, T] := ⟨SemidirectProduct.inr, continuous_of_discreteTopology⟩
  let s := ι.comp q
  let g : Generator → W[half, Δ, T]
    | .frobenius => s (TamePresentation.sigma p)
    | .inertia => s (TamePresentation.tau p)
    | .wildZero => SemidirectProduct.inl a
    | .wildOne => SemidirectProduct.inl b
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    change TamePresentation.relator p (s.toMonoidHom (TamePresentation.sigma p))
      (s.toMonoidHom (TamePresentation.tau p)) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff p _ _).mpr (TamePresentation.relation p), map_one]
  let N := closedNormalClosure {g .wildZero, g .wildOne}
  let π : W[half, Δ, T] →ₜ* T :=
    ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hN : N ≤ π.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal π.isClosed_ker
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
  have hP : IsPGroup p N := by
    intro z
    refine ⟨1, Subtype.ext ?_⟩
    change z.val ^ (p ^ 1) = 1
    have hz : z.val = SemidirectProduct.inl z.val.left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp (hN z.property))
    have hpow : z.val.left ^ (p ^ 1) = 1 := by
      funext t
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    rw [congrArg (fun w : W[half, Δ, T] => w ^ (p ^ 1)) hz, ← map_pow, hpow, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro V
    exact ⟨inferInstance, hP.to_quotient (V : Subgroup N)⟩
  let Φ := lift p h g ht hr hw
  have hΦ (i : Generator) : Φ (generator p h i) = g i := lift_generator p h g ht hr hw i
  have hSec : Φ.comp (tameSection p h) = s := by
    apply TamePresentation.hom_ext
    · change Φ (tameSection p h (TamePresentation.sigma p)) = g .frobenius
      rw [tameSection_frobenius, hΦ]
    · change Φ (tameSection p h (TamePresentation.tau p)) = g .inertia
      rw [tameSection_inertia, hΦ]
  have hProj : π.comp Φ = q.comp (tameProjection p h) := by
    apply hom_ext p h
    intro i
    change (Φ (generator p h i)).right = q (tameProjection p h (generator p h i))
    rw [hΦ]
    cases i
    · rw [tameProjection_frobenius]
      rfl
    · rw [tameProjection_inertia]
      rfl
    · rw [tameProjection_wildZero, map_one]
      exact SemidirectProduct.right_inl _
    · rw [tameProjection_wildOne, map_one]
      exact SemidirectProduct.right_inl _
  exact ⟨Φ, fun t => DFunLike.congr_fun hSec t, fun u => DFunLike.congr_fun hProj u,
    hΦ .wildZero, hΦ .wildOne⟩

variable [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The cyclotomic and regular marked characters on the actual open preimage have
zero cup product. The regular profile and the coefficient of the cyclotomic line
can be chosen independently. -/
theorem exists_cyclotomic_regular_characters_cup_eq_zero (hp : 2 < p) (h : ℤ_[p]ˣ)
    (hm : h ^ (p - 1) = 1) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →ₜ* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (χ : Δ →* ℤ_[p]ˣ)
    (hσ : χ (κ (q (TamePresentation.sigma p))) = 1)
    (hτ : χ (κ (q (TamePresentation.tau p))) = h)
    (c : R[p]) (b : Δ → R[p]) :
    let X := ((κ.comp q).comp (tameProjection p h)).toMonoidHom.ker
    let E := ZMod.ringEquivCongr (pow_one p)
    let a (z : Δ) := PadicInt.toZModPow (p := p) 1 (↑(χ z) : ℤ_[p]) * c
    ∃ α β : ContinuousH1ZMod (p := p) (G := X),
      (∀ t (x : X), x.val = tameSection p h t →
        α (Additive.ofMul x) = 0 ∧ β (Additive.ofMul x) = 0) ∧
      (∀ t (x : X), x.val = tameSection p h t * generator p h .wildZero * (tameSection p h t)⁻¹ →
        α (Additive.ofMul x) = E (a (κ (q t))) ∧ β (Additive.ofMul x) = 0) ∧
      (∀ t (x : X), x.val = tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        α (Additive.ofMul x) = 0 ∧ β (Additive.ofMul x) = E (b (κ (q t)))) ∧
      continuousH1CupClassLifted α β = 0 := by
  intro X E a
  let A (z : Δ) : Heisenberg half := ⟨a z, 0, 0⟩
  let B (z : Δ) : Heisenberg half := ⟨0, b z, 0⟩
  have hr := wildRelator_cyclotomicRegular_eq_one p hp h hm hhalf q κ.toMonoidHom hTranslate
    χ hσ hτ c b
  obtain ⟨Φ, hSec, hproj, hZero, hOne⟩ := exists_pureTame_modelHeisenbergLift p h q A B hr
  let k := (κ.comp q).comp (tameProjection p h)
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (ProCGroups.ContinuousMonoidHom.isClosed_ker k).isCompact
  let : TopologicalSpace (Heisenberg (E half)) := ⊥
  let : DiscreteTopology (Heisenberg (E half)) := ⟨rfl⟩
  let eval (w : W[half, Δ, T]) : Heisenberg (E half) :=
    ⟨E (w.left 1).first, E (w.left 1).second, E (w.left 1).central⟩
  let Θ : X →ₜ* Heisenberg (E half) :=
    { toFun := fun x => eval (Φ x.val)
      map_one' := by
        change eval (Φ 1) = 1
        rw [map_one]
        apply Heisenberg.ext <;> exact E.map_zero
      map_mul' := fun x y => by
        have hx : κ (Φ x.val).right = 1 := by
          rw [hproj]
          exact MonoidHom.mem_ker.mp x.property
        have hy : (Φ (x.val * y.val)).left (1 : Δ) = (Φ x.val).left 1 * (Φ y.val).left 1 := by
          rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hx, mul_one]
        apply Heisenberg.ext
        · change E ((Φ (x.val * y.val)).left 1).first = _
          rw [hy, Heisenberg.first_mul, map_add]
          rfl
        · change E ((Φ (x.val * y.val)).left 1).second = _
          rw [hy, Heisenberg.second_mul, map_add]
          rfl
        · change E ((Φ (x.val * y.val)).left 1).central = _
          rw [hy, Heisenberg.central_mul, map_add, map_add, map_mul, map_sub, map_mul, map_mul]
          rfl
      continuous_toFun := (continuous_of_discreteTopology (f := eval)).comp
        (Φ.continuous_toFun.comp continuous_subtypeVal) }
  let α : ContinuousH1ZMod (p := p) (G := X) :=
    { toFun := fun x => (Θ x.toMul).first
      map_zero' := by
        change (Θ 1).first = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).first = _
        rw [map_mul, Heisenberg.first_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.first)).comp
        Θ.continuous_toFun }
  let β : ContinuousH1ZMod (p := p) (G := X) :=
    { toFun := fun x => (Θ x.toMul).second
      map_zero' := by
        change (Θ 1).second = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).second = _
        rw [map_mul, Heisenberg.second_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.second)).comp
        Θ.continuous_toFun }
  have hEval (t : TamePresentation.Carrier p) (x : X) (g : Carrier p h)
      (v : Δ → Heisenberg half) (hg : Φ g = SemidirectProduct.inl v)
      (hx : x.val = tameSection p h t * g * (tameSection p h t)⁻¹) :
      (Φ x.val).left 1 = v (κ (q t)) := by
    rw [hx, map_mul, map_mul, map_inv, hSec, hg, ← map_inv, ← SemidirectProduct.inl_aut]
    change v ((q t)⁻¹ • (1 : Δ)) = _
    rw [hTranslate, one_mul]
  refine ⟨α, β, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    change E ((Φ x.val).left 1).first = 0 ∧ E ((Φ x.val).left 1).second = 0
    rw [hx, hSec]
    exact ⟨E.map_zero, E.map_zero⟩
  · intro t x hx
    change E ((Φ x.val).left 1).first = E (a (κ (q t))) ∧ E ((Φ x.val).left 1).second = 0
    rw [hEval t x _ A hZero hx]
    exact ⟨rfl, E.map_zero⟩
  · intro t x hx
    change E ((Φ x.val).left 1).first = 0 ∧ E ((Φ x.val).left 1).second = E (b (κ (q t)))
    rw [hEval t x _ B hOne hx]
    exact ⟨E.map_zero, rfl⟩
  · have hhalf' : E half + E half = 1 := by rw [← map_add, hhalf, map_one]
    exact (exists_heisenbergLift_iff_cup_eq_zero hhalf' α β).mp ⟨Θ, fun _ => rfl, fun _ => rfl⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable {T Δ : Type*} [Group T] [Group Δ] [Finite T] [Finite Δ]
variable [TopologicalSpace T] [DiscreteTopology T] [MulAction T Δ]

local notation "R" => ZMod (p ^ depth)
local notation "W[" half "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable {half : ZMod (p ^ depth)}
variable [TopologicalSpace (PermutationalWreathProduct (Heisenberg half) Δ T)]
  [Finite (PermutationalWreathProduct (Heisenberg half) Δ T)]
  [DiscreteTopology (PermutationalWreathProduct (Heisenberg half) Δ T)]

include hf n a b in
/-- The original full relator vanishes on an independent cyclotomic first axis
and all regular second axes. Its normalized word uses the original inverse
character stream, and its ordered commutators retain both parity cases. -/
theorem wildRelator_cyclotomicRegular_eq_one
    (hp : 2 < p) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (χ : Δ →* Rˣ)
    (hχσ : (χ (κ (q (TamePresentation.sigma (p ^ f)))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (κ (q (TamePresentation.tau (p ^ f)))) ^ (p - 1) = 1)
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑(χ (κ (q (TamePresentation.tau (p ^ f)))))⁻¹ : R) ^ j)
    (c : R) (B : ℕ → Δ → R) (hB₀ : B 0 = 0) :
    wildRelator p f n depth g β a b
      (SemidirectProduct.inr (q (TamePresentation.sigma (p ^ f))) : W[half])
      (SemidirectProduct.inr (q (TamePresentation.tau (p ^ f))))
      (fun i => if i = 0 then
        SemidirectProduct.inl (fun z => ⟨(χ z : R) * c, 0, 0⟩) else
        SemidirectProduct.inl (fun z => ⟨0, B i z, 0⟩)) = 1 := by
  let v (z : Δ) := (χ z : R) * c
  let σ := q (TamePresentation.sigma (p ^ f))
  let τ := q (TamePresentation.tau (p ^ f))
  let j : T →* W[half] := SemidirectProduct.inr
  let i : (Δ → Heisenberg half) →* W[half] := SemidirectProduct.inl
  let s : TamePresentation.Carrier (p ^ f) →ₜ* W[half] :=
    (⟨j, continuous_of_discreteTopology⟩ : T →ₜ* W[half]).comp q
  let x₀ := i (fun z => ⟨v z, 0, 0⟩)
  let y₀ := i (fun z => ⟨0, v z, 0⟩)
  let z (k : ℕ) := i (fun t => ⟨0, B k t, 0⟩)
  let x (k : ℕ) := if k = 0 then x₀ else z k
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change q (TamePresentation.sigma (p ^ f)) * q (TamePresentation.tau (p ^ f)) *
      (q (TamePresentation.sigma (p ^ f)))⁻¹ = q (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hpe : ¬ p ∣ orderOf τ := by
    have hc := orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) hTame
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff hf (orderOf τ) p).mp hc).symm
  have heχ : χ (κ τ) ^ orderOf τ = 1 := by
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hs (z : Δ) : v (z * κ σ) = PadicInt.toZModPow depth (g : ℤ_[p]) * v z := by
    change (χ (z * κ σ) : R) * c =
      PadicInt.toZModPow depth (g : ℤ_[p]) * ((χ z : R) * c)
    rw [map_mul, Units.val_mul, hχσ, mul_assoc, mul_left_comm]
  have ht (z : Δ) : v (z * κ τ) = (χ (κ τ) : R) * v z := by
    change (χ (z * κ τ) : R) * c = (χ (κ τ) : R) * ((χ z : R) * c)
    rw [map_mul, Units.val_mul, mul_assoc, mul_left_comm]
  have hy₀ : wildRelator p f n depth g β a b (j σ) (j τ)
      (fun k => if k = 0 then y₀ else 1) = 1 := by
    have hr : wildRelator p f n depth g β a b (j σ) (j τ)
        (fun k => if k = 0 then y₀ else 1) =
          (SemidirectProduct.inl (fun z : Δ => (⟨0, 0,
            -((0 : R) * (PadicInt.toZModPow depth (g : ℤ_[p]) * v z))⟩ :
              Heisenberg half)) : W[half]) :=
      wildRelator_cyclotomic_axis p depth f n g β a b
        (T := T) (Δ := Δ) (half₀ := half) κ hTranslate
        σ τ (χ (κ τ)) v 0 hβ (orderOf τ) (orderOf_pos τ) hpe
        (pow_orderOf_eq_one τ) hχτ heχ hhalf hs ht
    rw [hr]
    simp only [zero_mul, neg_zero]
    rfl
  let firstOfSecond : Heisenberg half →* Heisenberg half :=
    { toFun := fun w => ⟨w.second, 0, 0⟩
      map_one' := rfl
      map_mul' := fun u v => by
        apply Heisenberg.ext
        · rfl
        · change 0 = 0 + 0
          rw [add_zero]
        · change 0 = 0 + 0 + half * (u.second * 0 - 0 * v.second)
          ring }
  let C : W[half] →ₜ* W[half] :=
    ⟨permutationalWreathProductMapLeft firstOfSecond, continuous_of_discreteTopology⟩
  have hCj (t : T) : C (j t) = j t := by
    apply SemidirectProduct.ext
    · funext z
      exact firstOfSecond.map_one
    · rfl
  have hCy₀ : C y₀ = x₀ := rfl
  have hCseq : (fun k : ℕ => C (if k = 0 then y₀ else 1)) =
      fun k => if k = 0 then x₀ else 1 := by
    funext k
    by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left hk, hCy₀]
    · rw [ite_eq_right hk, ite_eq_right hk, map_one]
  have hx₀ : wildRelator p f n depth g β a b (j σ) (j τ)
      (fun k => if k = 0 then x₀ else 1) = 1 := by
    have hmap := congrArg C hy₀
    rw [map_wildRelator, hCj σ, hCj τ, hCseq, map_one] at hmap
    exact hmap
  have h₁ (k : ℕ) : 2 * k + 1 ≠ 0 := Nat.succ_ne_zero _
  have h₂ (k : ℕ) : 2 * k + 2 ≠ 0 := Nat.succ_ne_zero _
  have h₃ (k : ℕ) : 2 * k + 3 ≠ 0 := Nat.succ_ne_zero _
  have hScalarProduct (y : W[half]) :
      commutatorProduct n (fun k => if k = 0 then x₀ else 1) y = 1 := by
    unfold commutatorProduct
    split_ifs <;>
      simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_right (h₁ _),
        ite_eq_right (h₂ _), ite_eq_right (h₃ _), commutatorWord, inv_one,
        one_mul, mul_one, mul_inv_cancel, List.map_const', List.prod_replicate, one_pow]
  let L := padicPower p
    (normalizedWord p (fun k => (β (TamePresentation.tau (p ^ f) ^ k) : ℤ_[p])) x₀ (j τ) 1)
    (g : ℤ_[p])
  have hHead : (j σ * x₀ * (j σ)⁻¹)⁻¹ * L = 1 := by
    rw [wildRelator, ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
      one_pow, hScalarProduct, mul_one, mul_one] at hx₀
    exact hx₀
  have hZ₀ : z 0 = 1 := by
    have hv : (fun t => (⟨0, B 0 t, 0⟩ : Heisenberg half)) = 1 := by
      funext t
      rw [congrFun hB₀ t]
      rfl
    change i (fun t => ⟨0, B 0 t, 0⟩) = 1
    rw [hv, map_one]
  have hNorm : normalizedWord p
      (fun k => (β (TamePresentation.tau (p ^ f) ^ k) : ℤ_[p])) 1 (j τ) 1 = 1 := by
    have hn := congrArg s (normalizedWord_one_tame p f hf
      (fun k => (β (TamePresentation.tau (p ^ f) ^ k) : ℤ_[p])) 1)
    rw [map_normalizedWord, map_one] at hn
    exact hn
  have hTail : z 1 ^ (p ^ depth) *
      commutatorProduct n z (wildAuxiliary p f β a b (j σ) (j τ) (z 1)) = 1 := by
    have hr := wildRelator_eq_one_of_secondAxis p f n depth hf g β a b hp s B hB₀
    change wildRelator p f n depth g β a b (j σ) (j τ) z = 1 at hr
    rw [wildRelator, hZ₀, hNorm, padicPower, one_profinitePower,
      mul_one, mul_inv_cancel, inv_one, one_mul] at hr
    simpa only [one_mul] using hr
  have hProduct (y : W[half]) : commutatorProduct n x y = commutatorProduct n z y := by
    simp only [commutatorProduct, x, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
      ite_eq_right (h₁ _), ite_eq_right (h₂ _), ite_eq_right (h₃ _)]
  have hX₀ : x 0 = x₀ := ite_eq_left rfl
  have hX₁ : x 1 = z 1 := ite_eq_right (by decide : (1 : ℕ) ≠ 0)
  change wildRelator p f n depth g β a b (j σ) (j τ) x = 1
  calc
    _ = ((j σ * x₀ * (j σ)⁻¹)⁻¹ * L) *
        (z 1 ^ (p ^ depth) *
          commutatorProduct n z (wildAuxiliary p f β a b (j σ) (j τ) (z 1))) := by
      rw [wildRelator, hX₀, hX₁, hProduct]
      simp only [L, mul_assoc]
    _ = 1 := by rw [hHead, hTail, mul_one]

variable [TopologicalSpace Δ]

/-- The cyclotomic and regular axes lift together, retaining the tame
projection and the prescribed wild profiles. -/
private theorem exists_cyclotomicRegularLift
    (hp : 2 < p) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* T)
    (κ : T →ₜ* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (χ : Δ →* Rˣ)
    (hχσ : (χ (κ (q (TamePresentation.sigma (p ^ f)))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (κ (q (TamePresentation.tau (p ^ f)))) ^ (p - 1) = 1)
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑(χ (κ (q (TamePresentation.tau (p ^ f)))))⁻¹ : R) ^ j)
    (c : R) (A : Fin n → Δ → R) :
    let profile : Fin (n + 1) → Δ → Heisenberg half :=
      Fin.cases (fun z => ⟨(χ z : R) * c, 0, 0⟩) (fun k z => ⟨0, A k z, 0⟩)
    ∃ Φ : Carrier p f n depth g β a b →ₜ* W[half],
      (∀ k : Fin (n + 1), Φ (generator p f n depth g β a b (.inr k)) =
        SemidirectProduct.inl (profile k)) ∧
      (∀ t, Φ (tameSection p f n depth g β a b t) = SemidirectProduct.inr (q t)) ∧
      ∀ x, (Φ x).right = q (tameProjection p f n depth g β a b hf x) := by
  intro profile
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let s : TamePresentation.Carrier (p ^ f) →ₜ* W[half] :=
    (⟨SemidirectProduct.inr, continuous_of_discreteTopology⟩ : T →ₜ* W[half]).comp q
  let v : Generator n → W[half]
    | .inl .frobenius => s (TamePresentation.sigma (p ^ f))
    | .inl .inertia => s (TamePresentation.tau (p ^ f))
    | .inr k => SemidirectProduct.inl (profile k)
  have ht : TamePresentation.relator (p ^ f) (v (.inl .frobenius))
      (v (.inl .inertia)) = 1 := by
    change TamePresentation.relator (p ^ f)
      (s.toMonoidHom (TamePresentation.sigma (p ^ f)))
      (s.toMonoidHom (TamePresentation.tau (p ^ f))) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff (p ^ f) _ _).mpr
        (TamePresentation.relation (p ^ f)), map_one]
  let B (k : ℕ) : Δ → R :=
    if hk : k < n + 1 then Fin.cases 0 A ⟨k, hk⟩ else 0
  have hB₀ : B 0 = 0 := by
    change (if hk : 0 < n + 1 then
      Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0 A ⟨0, hk⟩ else 0) = 0
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hSeq : wildSequence n v = fun k => if k = 0 then
      (SemidirectProduct.inl (fun z => ⟨(χ z : R) * c, 0, 0⟩) : W[half]) else
      SemidirectProduct.inl (fun z => ⟨0, B k z, 0⟩) := by
    funext k
    cases k with
    | zero =>
      rw [wildSequence_of_lt n v 0 (Nat.zero_lt_succ n), ite_eq_left rfl]
      rfl
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      by_cases hk : k + 1 < n + 1
      · rw [wildSequence_of_lt n v (k + 1) hk]
        change SemidirectProduct.inl (profile ⟨k + 1, hk⟩) =
          SemidirectProduct.inl (fun z => (⟨0,
            (if hk' : k + 1 < n + 1 then
              Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0 A ⟨k + 1, hk'⟩ else 0) z,
            0⟩ : Heisenberg half))
        rw [dite_eq_left hk]
        rfl
      · rw [wildSequence, dite_eq_right hk]
        change 1 = SemidirectProduct.inl (fun z => (⟨0,
          (if hk' : k + 1 < n + 1 then
            Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0 A ⟨k + 1, hk'⟩ else 0) z,
          0⟩ : Heisenberg half))
        rw [dite_eq_right hk]
        exact (map_one (SemidirectProduct.inl : (Δ → Heisenberg half) →* W[half])).symm
  have hr : wildRelator p f n depth g β a b (v (.inl .frobenius))
      (v (.inl .inertia)) (wildSequence n v) = 1 := by
    rw [hSeq]
    exact wildRelator_cyclotomicRegular_eq_one p f n depth hf g β a b
      hp hhalf q κ.toMonoidHom hTranslate χ hχσ hχτ hβ c B hB₀
  let K := (SemidirectProduct.rightHom : W[half] →* T).ker
  have hpK : IsPGroup p K := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    refine ⟨depth, Subtype.ext ?_⟩
    change (x : W[half]) ^ (p ^ depth) = 1
    have hx : (x : W[half]) = SemidirectProduct.inl (x : W[half]).left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp x.property)
    have hpow : (x : W[half]).left ^ (p ^ depth) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    rw [congrArg (fun w : W[half] => w ^ (p ^ depth)) hx, ← map_pow, hpow, map_one]
  have hsub : closedNormalClosure (Set.range (fun k : Fin (n + 1) => v (.inr k))) ≤ K :=
    closedNormalClosure_le_closed_normal
      («R» := Set.range (fun k : Fin (n + 1) => v (.inr k))) (N := K)
      (isClosed_discrete (K : Set W[half])) (fun w hw => by
        obtain ⟨k, rfl⟩ := hw
        exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _))
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun k : Fin (n + 1) => v (.inr k)))) := by
    have hgroup : IsPGroup p
        (closedNormalClosure (Set.range (fun k : Fin (n + 1) => v (.inr k)))) :=
      hpK.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    exact HasOpenNormalBasisInClass.of_finite_discrete
      (G := ↥(closedNormalClosure (Set.range (fun k : Fin (n + 1) => v (.inr k)))))
      (FiniteGroupClass.pGroup_formation p).quotientClosed ⟨inferInstance, hgroup⟩
  let Φ := lift p f n depth g β a b v ht hr hw
  have hΦ (k : Generator n) : Φ (generator p f n depth g β a b k) = v k :=
    lift_generator p f n depth g β a b v ht hr hw k
  have hSec : Φ.comp (tameSection p f n depth g β a b) = s := by
    apply TamePresentation.hom_ext
    · change Φ (tameSection p f n depth g β a b (TamePresentation.sigma (p ^ f))) = _
      rw [tameSection_frobenius, hΦ]
    · change Φ (tameSection p f n depth g β a b (TamePresentation.tau (p ^ f))) = _
      rw [tameSection_inertia, hΦ]
  let proj : W[half] →ₜ* T := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hProj : proj.comp Φ = q.comp (tameProjection p f n depth g β a b hf) := by
    apply hom_ext p f n depth g β a b
    intro k
    change (Φ (generator p f n depth g β a b k)).right =
      q (tameProjection p f n depth g β a b hf (generator p f n depth g β a b k))
    rw [hΦ]
    cases k with
    | inl k =>
      cases k
      · rw [tameProjection_frobenius]
        rfl
      · rw [tameProjection_inertia]
        rfl
    | inr k =>
      rw [tameProjection_wild, map_one]
      rfl
  exact ⟨Φ, fun k => hΦ (.inr k), DFunLike.congr_fun hSec, DFunLike.congr_fun hProj⟩

variable [DiscreteTopology Δ]

/-- Independent cyclotomic and regular profiles give actual integral characters
on the same full tame preimage with zero cup. The characters descend through
the original finite-extension relator and keep every marked generator value. -/
theorem exists_cyclotomic_regular_characters_cup_eq_zero
    (hp : 2 < p) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* T)
    (κ : T →ₜ* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (χ : Δ →* Rˣ)
    (hχσ : (χ (κ (q (TamePresentation.sigma (p ^ f)))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (κ (q (TamePresentation.tau (p ^ f)))) ^ (p - 1) = 1)
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑(χ (κ (q (TamePresentation.tau (p ^ f)))))⁻¹ : R) ^ j)
    (c : R) (A : Fin n → Δ → R) :
    let X := ((κ.comp q).comp (tameProjection p f n depth g β a b hf)).toMonoidHom.ker
    ∃ α η : ContinuousH1ZMod (p := p ^ depth) (G := X),
      (∀ (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t →
          α (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = 0) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr 0) *
            (tameSection p f n depth g β a b t)⁻¹ →
          α (Additive.ofMul x) = (χ (κ (q t)) : R) * c ∧ η (Additive.ofMul x) = 0) ∧
      (∀ (k : Fin n) (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr k.succ) *
            (tameSection p f n depth g β a b t)⁻¹ →
          α (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = A k (κ (q t))) ∧
      continuousH1CupClassLifted (p := p ^ depth) (G := X) α η = 0 := by
  intro X
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let profile : Fin (n + 1) → Δ → Heisenberg half :=
    Fin.cases (fun z => ⟨(χ z : R) * c, 0, 0⟩) (fun k z => ⟨0, A k z, 0⟩)
  obtain ⟨Φ, hWild, hSecEval, hRight⟩ :=
    exists_cyclotomicRegularLift p f n depth hf g β a b hp hhalf q κ hTranslate χ hχσ hχτ hβ c A
  let ν := (κ.comp q).comp (tameProjection p f n depth g β a b hf)
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp (ProCGroups.ContinuousMonoidHom.isClosed_ker ν).isCompact
  let : TopologicalSpace (Heisenberg half) := ⊥
  let : DiscreteTopology (Heisenberg half) := ⟨rfl⟩
  let Θ : X →ₜ* Heisenberg half :=
    { toFun := fun x => (Φ x.val).left 1
      map_one' := by
        change (Φ 1).left 1 = 1
        rw [map_one]
        rfl
      map_mul' := fun x y => by
        have hxRight : κ (Φ x.val).right = 1 := by
          rw [hRight]
          exact MonoidHom.mem_ker.mp x.property
        change (Φ (x.val * y.val)).left 1 = (Φ x.val).left 1 * (Φ y.val).left 1
        rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hxRight, mul_one]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun w : W[half] => w.left 1)).comp
          (Φ.continuous_toFun.comp continuous_subtypeVal) }
  let α : ContinuousH1ZMod (p := p ^ depth) (G := X) :=
    { toFun := fun x => (Θ x.toMul).first
      map_zero' := by
        change (Θ 1).first = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).first = _
        rw [map_mul, Heisenberg.first_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.first)).comp
        Θ.continuous_toFun }
  let η : ContinuousH1ZMod (p := p ^ depth) (G := X) :=
    { toFun := fun x => (Θ x.toMul).second
      map_zero' := by
        change (Θ 1).second = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).second = _
        rw [map_mul, Heisenberg.second_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.second)).comp
        Θ.continuous_toFun }
  have hEval (k : Fin (n + 1)) (t : TamePresentation.Carrier (p ^ f)) (x : X)
      (hx : x.val = tameSection p f n depth g β a b t *
        generator p f n depth g β a b (.inr k) *
          (tameSection p f n depth g β a b t)⁻¹) :
      (Φ x.val).left 1 = profile k (κ (q t)) := by
    rw [hx, map_mul, map_mul, map_inv, hSecEval, hWild, ← map_inv,
      ← SemidirectProduct.inl_aut]
    change profile k ((q t)⁻¹ • (1 : Δ)) = _
    rw [hTranslate, one_mul]
  refine ⟨α, η, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    change ((Φ x.val).left 1).first = 0 ∧ ((Φ x.val).left 1).second = 0
    rw [hx, hSecEval]
    exact ⟨rfl, rfl⟩
  · intro t x hx
    change ((Φ x.val).left 1).first = _ ∧ ((Φ x.val).left 1).second = 0
    rw [hEval 0 t x hx]
    exact ⟨rfl, rfl⟩
  · intro k t x hx
    change ((Φ x.val).left 1).first = 0 ∧ ((Φ x.val).left 1).second = _
    rw [hEval k.succ t x hx]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, hl, _⟩ := exists_cupCocycleLift_of_heisenbergLift
      hhalf (ContinuousMonoidHom.id X) α η Θ (fun _ => rfl) (fun _ => rfl)
    exact (exists_integralCocycleSection_iff_class_eq_zero
      (continuousH1CupHomogeneousTwoCocycleLifted α η)).mp ⟨l, hl⟩

end JannsenWingberg.FiniteExtensionModel
