/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.JannsenWingberg.Cohomology.HeisenbergCup
public import Nyll.JannsenWingberg.Cohomology.ModelH2Trace
public import Nyll.JannsenWingberg.Cohomology.TameCupEvaluation
public import Nyll.JannsenWingberg.Cohomology.TameCupFaces
public import Nyll.JannsenWingberg.Cohomology.TameCupLift
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryCoefficients
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame

/-! # The determinant trace of the regular wild block over `ℚ_p` -/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassFormation ProCGroups.Presentations ProCGroups.WreathProducts

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime]

local notation "R[" p "]" => ZMod (p ^ 1)
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable {T Δ : Type*} [Group T] [Group Δ] [Finite T]
variable [TopologicalSpace T] [DiscreteTopology T]

/-- The two normalized averages and the four translates of the auxiliary word on a
right-regular profile. The two averaging elements are assumed to have common period `e`
when this operator is used to evaluate the auxiliary word. -/
def wildAuxiliaryRegularProfile (h : ℤ_[p]ˣ) (κ : T →* Δ) (σ τ : T) (e : ℕ)
    (a : Δ → R[p]) : Δ → R[p] :=
  let ρ : T →* (Δ → R[p]) ≃ₗ[R[p]] (Δ → R[p]) :=
    characterRightTranslationAction.comp κ
  let σ₂ := profinitePower σ π₂
  let τ₂ := profinitePower τ π₂
  let U := τ₂ ^ (p + 1)
  let V := σ₂ * τ₂ ^ ((p - 1) / 2)
  let Z := τ₂ ^ ((p + 1) / 2)
  let h₂ := h ^ (zHatReduction (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) π₂).val
  let b₁ := PadicInt.toZModPow (p := p) 1 (↑((h₂⁻¹) ^ (p + 1)) : ℤ_[p])
  let b₂ := PadicInt.toZModPow (p := p) 1 (↑((h₂⁻¹) ^ ((p - 1) / 2)) : ℤ_[p])
  let n := e * (p - 1)
  let d := ((n : R[p])⁻¹)
  let u := weightedInertiaAverage ρ b₁ (U ^ 2) n d a
  let v := weightedInertiaAverage ρ b₂ (V ^ 2) n d u
  ρ U a + ρ V u + ρ (σ₂ * Z) v + ρ Z v

variable [MulAction T Δ] [Finite Δ] {half : R[p]}

local notation "W[" half ", " Δ ", " T "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable [TopologicalSpace W[half, Δ, T]] [Finite W[half, Δ, T]]
  [DiscreteTopology W[half, Δ, T]]

/-- The regular block of the actual wild relator in a determinant wreath lift is
central. Its central value is the determinant against the auxiliary profile. -/
theorem wildRelator_regularHeisenberg
    (h : ℤ_[p]ˣ) (hm : h ^ (p - 1) = 1) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e)
    (hU : ((profinitePower (q (TamePresentation.tau p)) π₂) ^ (p + 1)) ^ e = 1)
    (hV : (profinitePower (q (TamePresentation.sigma p)) π₂ *
      (profinitePower (q (TamePresentation.tau p)) π₂) ^ ((p - 1) / 2)) ^ e = 1)
    (a b : Δ → R[p]) :
    let σ := q (TamePresentation.sigma p)
    let τ := q (TamePresentation.tau p)
    let Y := wildAuxiliaryRegularProfile p h κ σ τ e
    wildRelator p h (SemidirectProduct.inr σ : W[half, Δ, T]) (SemidirectProduct.inr τ) 1
      (SemidirectProduct.inl (fun z => ⟨a z, b z, 0⟩)) =
      SemidirectProduct.inl (fun z => Heisenberg.centralInclusion
        (Multiplicative.ofAdd (a z * Y b z - b z * Y a z))) := by
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let ρ : T →* (Δ → R[p]) ≃ₗ[R[p]] (Δ → R[p]) :=
    characterRightTranslationAction.comp κ
  let E := Multiplicative (Δ → R[p]) ⋊[multiplicativeLinearAction ρ] T
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  let Y := wildAuxiliaryRegularProfile p h κ σ τ e
  let j : T →* W[half, Δ, T] := SemidirectProduct.inr
  let i : (Δ → Heisenberg half) →* W[half, Δ, T] := SemidirectProduct.inl
  let v (z : Δ) : Heisenberg half := ⟨a z, b z, 0⟩
  let x := i v
  let y := wildAuxiliary p h (j σ) (j τ) x
  have hProjection (c : Heisenberg half →* Multiplicative (R[p])) :
      y.right = 1 ∧ (fun z => (c (y.left z)).toAdd) = Y (fun z => (c (v z)).toAdd) := by
    let base : (Δ → Heisenberg half) →* Multiplicative (Δ → R[p]) :=
      { toFun := fun f => Multiplicative.ofAdd (fun z => (c (f z)).toAdd)
        map_one' := by
          apply Multiplicative.toAdd.injective
          funext z
          change (c 1).toAdd = 0
          rw [map_one]
          rfl
        map_mul' := fun f g => by
          apply Multiplicative.toAdd.injective
          funext z
          change (c (f z * g z)).toAdd = (c (f z)).toAdd + (c (g z)).toAdd
          rw [map_mul]
          rfl }
    let F : W[half, Δ, T] →ₜ* E :=
      ⟨SemidirectProduct.map base (MonoidHom.id T) (fun t => by
        apply MonoidHom.ext
        intro f
        apply Multiplicative.toAdd.injective
        funext z
        change (c (f (t⁻¹ • z))).toAdd = (c (f (z * κ t))).toAdd
        rw [hTranslate]), continuous_of_discreteTopology⟩
    have hFj (t : T) : F (j t) = (SemidirectProduct.inr t : E) := by
      apply SemidirectProduct.ext
      · change base 1 = 1
        rw [map_one]
      · rfl
    have hFx : F x = (SemidirectProduct.inl
        (Multiplicative.ofAdd (fun z => (c (v z)).toAdd)) : E) := rfl
    have hF : F y =
        SemidirectProduct.inl (Multiplicative.ofAdd (Y (fun z => (c (v z)).toAdd))) := by
      change F (wildAuxiliary p h (j σ) (j τ) x) = _
      simp only [map_wildAuxiliary, hFj, hFx]
      exact wildAuxiliary_eq_weightedInertiaAverages p 1 ρ h hm σ τ _
        e he hpe hU hV
    exact ⟨congrArg SemidirectProduct.right hF, congrArg (fun w : E => w.left.toAdd) hF⟩
  let c₁ : Heisenberg half →* Multiplicative (R[p]) :=
    { toFun := fun w => Multiplicative.ofAdd w.first
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let c₂ : Heisenberg half →* Multiplicative (R[p]) :=
    { toFun := fun w => Multiplicative.ofAdd w.second
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hyRight : y.right = 1 := (hProjection c₁).1
  have hy₁ : (fun z => (y.left z).first) = Y a := (hProjection c₁).2
  have hy₂ : (fun z => (y.left z).second) = Y b := (hProjection c₂).2
  have hy : y = i y.left := SemidirectProduct.ext rfl hyRight
  have hxP : x ^ p = 1 := by
    have hm' : v ^ (p ^ 1) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    have hp' : (i v) ^ (p ^ 1) = 1 := by rw [← map_pow, hm', map_one]
    simpa only [pow_one] using hp'
  have hAngle : angleWord p h 1 (j τ) = 1 := by
    let s : TamePresentation.Carrier p →ₜ* W[half, Δ, T] :=
      (⟨j, continuous_of_discreteTopology⟩ : T →ₜ* W[half, Δ, T]).comp q
    have ha := congrArg s (wildRelator_tame p h)
    rw [wildRelator_one_one, map_angleWord, map_one] at ha
    exact ha
  change wildRelator p h (j σ) (j τ) 1 x = _
  simp only [wildRelator, hAngle, hxP, one_mul, mul_one, inv_one, mul_inv_cancel]
  change x * y * x⁻¹ * y⁻¹ = i _
  rw [hy]
  change i v * i y.left * (i v)⁻¹ * (i y.left)⁻¹ = _
  rw [← map_inv i, ← map_inv i, ← map_mul i, ← map_mul i, ← map_mul i]
  apply congrArg i
  funext z
  change v z * y.left z * (v z)⁻¹ * (y.left z)⁻¹ =
    Heisenberg.centralInclusion (Multiplicative.ofAdd (a z * Y b z - b z * Y a z))
  rw [Heisenberg.commutator_eq hhalf]
  change Heisenberg.centralInclusion
    (Multiplicative.ofAdd (a z * (y.left z).second - b z * (y.left z).first)) = _
  rw [congrFun hy₁ z, congrFun hy₂ z]

/-- The determinant lift with the two regular vector profiles extends over the relative
free group, and the extra wild relator has the specified central profile. -/
theorem exists_relativeRegularHeisenbergLift
    (h : ℤ_[p]ˣ) (hm : h ^ (p - 1) = 1) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e)
    (hU : ((profinitePower (q (TamePresentation.tau p)) π₂) ^ (p + 1)) ^ e = 1)
    (hV : (profinitePower (q (TamePresentation.sigma p)) π₂ *
      (profinitePower (q (TamePresentation.tau p)) π₂) ^ ((p - 1) / 2)) ^ e = 1)
    (a b : Δ → R[p]) :
    let σ := q (TamePresentation.sigma p)
    let τ := q (TamePresentation.tau p)
    let Y := wildAuxiliaryRegularProfile p h κ σ τ e
    let r := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
    ∃ θ : RelativeFree p →ₜ* W[half, Δ, T],
      (∀ t, θ (relativeTameSection p t) = SemidirectProduct.inr (q t)) ∧
      (∀ x, (θ x).right = q (tameProjection p h (fromRelativeFree p h x))) ∧
      θ (relativeGenerator p .wildZero) = 1 ∧
      θ (relativeGenerator p .wildOne) = SemidirectProduct.inl (fun z => ⟨a z, b z, 0⟩) ∧
      θ r = SemidirectProduct.inl (fun z => Heisenberg.centralInclusion
        (Multiplicative.ofAdd (a z * Y b z - b z * Y a z))) := by
  let : NeZero (1 * p ^ 1) :=
    ⟨Nat.mul_ne_zero Nat.one_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  let d : T →* Multiplicative (ZMod (1 * p ^ 1)) := 1
  let i : Δ → Fin 1 := fun _ => 0
  have hi (t : T) (z : Δ) : i (t⁻¹ • z) = unramifiedShift 1 (p ^ 1) (d t).toAdd (i z) := by
    change i z = unramifiedShift 1 (p ^ 1) 0 (i z)
    rw [unramifiedShift_zero]
  obtain ⟨θ, hsection, hx₀, hx₁⟩ := exists_relativeFreeLift_unramifiedCarry p
    (half := half) q d i hi 1 (fun z => ⟨a z, b z, 0⟩)
  have hs (t : TamePresentation.Carrier p) :
      θ (relativeTameSection p t) = SemidirectProduct.inr (q t) := by
    have ht := DFunLike.congr_fun hsection t
    change θ (relativeTameSection p t) = unramifiedCarryWreathSection d i hi (q t) at ht
    exact ht.trans (unramifiedCarryWreathSection_of_degree_zero d i hi (q t) rfl)
  have hσ : θ (relativeGenerator p .frobenius) =
      SemidirectProduct.inr (q (TamePresentation.sigma p)) := by
    rw [← relativeTameSection_sigma]
    exact hs _
  have hτ : θ (relativeGenerator p .inertia) =
      SemidirectProduct.inr (q (TamePresentation.tau p)) := by
    rw [← relativeTameSection_tau]
    exact hs _
  have hx₀' : θ (relativeGenerator p .wildZero) = 1 := hx₀.trans
    (map_one (SemidirectProduct.inl : (Δ → Heisenberg half) →* W[half, Δ, T]))
  let π : W[half, Δ, T] →ₜ* T :=
    ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hπ : π.comp θ = q.comp ((tameProjection p h).comp (fromRelativeFree p h)) := by
    apply relativeHom_ext p
    intro j
    change (θ (relativeGenerator p j)).right = q (tameProjection p h (generator p h j))
    cases j
    · rw [hσ, tameProjection_frobenius, SemidirectProduct.right_inr]
    · rw [hτ, tameProjection_inertia, SemidirectProduct.right_inr]
    · rw [hx₀', tameProjection_wildZero, SemidirectProduct.one_right, map_one]
    · rw [hx₁, tameProjection_wildOne, SemidirectProduct.right_inl, map_one]
  refine ⟨θ, hs, fun x => DFunLike.congr_fun hπ x, hx₀', hx₁, ?_⟩
  have hr : θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
      wildRelator p h (θ (relativeGenerator p .frobenius)) (θ (relativeGenerator p .inertia))
        (θ (relativeGenerator p .wildZero)) (θ (relativeGenerator p .wildOne)) := by
    rw [freeWildRelator, map_wildRelator, map_wildRelator]
    rfl
  rw [hr, hσ, hτ, hx₀', hx₁]
  exact wildRelator_regularHeisenberg p h hm hhalf q κ hTranslate e he hpe hU hV a b

omit [MulAction T Δ] [Finite Δ] in
/-- The auxiliary profile commutes with left translation because its factors are right
translations and weighted sums of right translations. -/
theorem wildAuxiliaryRegularProfile_leftTranslate
    (h : ℤ_[p]ˣ) (κ : T →* Δ) (σ τ : T) (e : ℕ)
    (a : Δ → R[p]) (g t : Δ) :
    wildAuxiliaryRegularProfile p h κ σ τ e (fun z => a (g * z)) t =
      wildAuxiliaryRegularProfile p h κ σ τ e a (g * t) := by
  let ρ : T →* (Δ → R[p]) ≃ₗ[R[p]] (Δ → R[p]) :=
    characterRightTranslationAction.comp κ
  have hshift (r : T) (b : Δ → R[p]) (z : Δ) : ρ r (fun x => b (g * x)) z =
      ρ r b (g * z) := by
    change b (g * (z * κ r)) = b ((g * z) * κ r)
    rw [mul_assoc]
  have havg (w d : R[p]) (r : T) (n : ℕ) (b : Δ → R[p]) :
      weightedInertiaAverage ρ w r n d (fun x => b (g * x)) =
        fun z => weightedInertiaAverage ρ w r n d b (g * z) := by
    funext z
    simp only [weightedInertiaAverage, Pi.smul_apply, Finset.sum_apply, hshift]
  dsimp only [ρ] at hshift havg
  unfold wildAuxiliaryRegularProfile
  simp only [Pi.add_apply, havg, hshift]

variable [Fintype Δ] [DecidableEq Δ]

omit [MulAction T Δ] [Finite Δ] in
/-- The weighted determinant trace on the pair of regular basis vectors at `1` and `γ`.
The coefficient at `γ` is the value at the identity of the auxiliary profile of that
basis vector. -/
theorem modelCharacterTrace_auxiliary_basis
    (h : ℤ_[p]ˣ) (κ : T →* Δ) (σ τ : T) (e : ℕ) (χ : Δ →* (R[p])ˣ) (γ : Δ) :
    let Y := wildAuxiliaryRegularProfile p h κ σ τ e
    let b (x z : Δ) : R[p] := if z = x then 1 else 0
    let c (x : Δ) := Y (b x) 1
    modelCharacterTrace χ (fun z => b 1 z * Y (b γ) z - b γ z * Y (b 1) z) =
      c γ - (↑(χ γ)⁻¹ : R[p]) * c γ⁻¹ := by
  let Y := wildAuxiliaryRegularProfile p h κ σ τ e
  let b (x z : Δ) : R[p] := if z = x then 1 else 0
  have hshift : (fun z => b 1 (γ * z)) = b γ⁻¹ := by
    funext z
    have h : γ * z = 1 ↔ z = γ⁻¹ := by
      constructor
      · intro hz
        calc
          z = γ⁻¹ * (γ * z) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
          _ = γ⁻¹ := by rw [hz, mul_one]
      · intro hz
        rw [hz, mul_inv_cancel]
    simp only [b, h]
  have hcoeff : Y (b 1) γ = Y (b γ⁻¹) 1 := by
    have ht := wildAuxiliaryRegularProfile_leftTranslate p h κ σ τ e (b 1) γ 1
    rw [hshift, mul_one] at ht
    exact ht.symm
  have hsum (d : Δ) (v : Δ → R[p]) :
      (∑ z : Δ, (↑(χ z)⁻¹ : R[p]) * (b d z * v z)) = (↑(χ d)⁻¹ : R[p]) * v d := by
    have hterm (z : Δ) : (↑(χ z)⁻¹ : R[p]) * (b d z * v z) =
        if z = d then (↑(χ z)⁻¹ : R[p]) * v z else 0 := by
      by_cases hz : z = d
      · simp only [b, hz, ite_true, one_mul]
      · simp only [b, hz, ite_false, zero_mul, mul_zero]
    simp only [hterm, Fintype.sum_ite_eq']
  change (∑ z : Δ, (↑(χ z)⁻¹ : R[p]) *
    (b 1 z * Y (b γ) z - b γ z * Y (b 1) z)) =
      Y (b γ) 1 - (↑(χ γ)⁻¹ : R[p]) * Y (b γ⁻¹) 1
  simp only [mul_sub, Finset.sum_sub_distrib, hsum, map_one, inv_one, Units.val_one,
    one_mul, hcoeff]

/-- For marked regular basis vectors, the trace of the actual finite Heisenberg relator
is the coefficient at `γ` minus the weighted coefficient at `γ⁻¹`. -/
theorem modelCharacterTrace_regularHeisenberg_basis
    (h : ℤ_[p]ˣ) (hm : h ^ (p - 1) = 1) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e)
    (hU : ((profinitePower (q (TamePresentation.tau p)) π₂) ^ (p + 1)) ^ e = 1)
    (hV : (profinitePower (q (TamePresentation.sigma p)) π₂ *
      (profinitePower (q (TamePresentation.tau p)) π₂) ^ ((p - 1) / 2)) ^ e = 1)
    (χ : Δ →* (R[p])ˣ) (γ : Δ) :
    let σ := q (TamePresentation.sigma p)
    let τ := q (TamePresentation.tau p)
    let b (x z : Δ) : R[p] := if z = x then 1 else 0
    let c (x : Δ) := wildAuxiliaryRegularProfile p h κ σ τ e (b x) 1
    let r := wildRelator p h (SemidirectProduct.inr σ : W[half, Δ, T])
      (SemidirectProduct.inr τ) 1 (SemidirectProduct.inl (fun z => ⟨b 1 z, b γ z, 0⟩))
    modelCharacterTrace χ (fun z => (r.left z).central) =
      c γ - (↑(χ γ)⁻¹ : R[p]) * c γ⁻¹ := by
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  let b (x z : Δ) : R[p] := if z = x then 1 else 0
  let Y := wildAuxiliaryRegularProfile p h κ σ τ e
  change modelCharacterTrace χ (fun z => ((wildRelator p h
    (SemidirectProduct.inr σ : W[half, Δ, T]) (SemidirectProduct.inr τ) 1
      (SemidirectProduct.inl (fun z => ⟨b 1 z, b γ z, 0⟩))).left z).central) = _
  rw [wildRelator_regularHeisenberg p h hm hhalf q κ hTranslate e he hpe hU hV (b 1) (b γ)]
  change modelCharacterTrace χ (fun z => b 1 z * Y (b γ) z - b γ z * Y (b 1) z) = _
  exact modelCharacterTrace_auxiliary_basis p h κ σ τ e χ γ

section ActualTrace

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

local notation "Tame[" p "]" => TamePresentation.Carrier p

local instance instMarkedRegularCupTopologicalGroup
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (v : H →ₜ* Tame[p]) (J : OpenNormalSubgroup Tame[p]) :
    IsTopologicalGroup (markedPreimage v J) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v J : Subgroup H)))

/-- The actual cohomology trace evaluates the cup of any two marked regular profiles as the
weighted determinant against the two auxiliary profiles. The characters have zero tame and
cyclotomic coordinates, and their regular coordinates are the two specified functions. -/
theorem exists_modelRegularCupTrace_on_tamePreimage (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup Tame[p]) [Fintype (Tame[p] ⧸ (J : Subgroup Tame[p]))]
    (s : Tame[p] ⧸ (J : Subgroup Tame[p]) → Tame[p])
    (hs : Function.RightInverse s (quotientProj J))
    (χ : Tame[p] ⧸ (J : Subgroup Tame[p]) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let D := Tame[p] ⧸ (J : Subgroup Tame[p])
    let q := quotientProj J
    let f := fromRelativeFree p h
    let π := tameProjection p h
    let U := markedPreimage (π.comp f) J
    let X := markedPreimage π J
    let j : U →ₜ* X := markedRestriction (πE := π.comp f) (πG := π) f rfl J
    let E := ZMod.ringEquivCongr (pow_one p)
    let e := Nat.card (Subgroup.zpowers (profinitePower (q (TamePresentation.tau p)) π₂) ⊔
      Subgroup.zpowers (profinitePower (q (TamePresentation.sigma p)) π₂) : Subgroup D)
    let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id D)
      (q (TamePresentation.sigma p)) (q (TamePresentation.tau p)) e
    let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    ∃ tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p,
      Function.Injective tr ∧ ∀ a b : D → R[p], ∃ α β : ContinuousH1ZMod (p := p) (G := X),
        (∀ (t : Tame[p]) (u : U),
          ((u : RelativeFree p) = relativeTameSection p t ∨ (u : RelativeFree p) =
            relativeTameSection p t * relativeGenerator p .wildZero * (relativeTameSection p t)⁻¹) →
          α (Additive.ofMul (j u)) = 0 ∧ β (Additive.ofMul (j u)) = 0) ∧
        (∀ (t : Tame[p]) (u : U), (u : RelativeFree p) =
          relativeTameSection p t * relativeGenerator p .wildOne * (relativeTameSection p t)⁻¹ →
          α (Additive.ofMul (j u)) = E (a (q t)) ∧ β (Additive.ofMul (j u)) = E (b (q t))) ∧
        tr (continuousH1CupClassLifted α β) =
          E (modelCharacterTrace χ₀ (fun z => a z * Y b z - b z * Y a z)) := by
  intro D q f π U X j E e Y χ₀
  let : DiscreteTopology D := inferInstance
  have hTame : q (TamePresentation.sigma p) * q (TamePresentation.tau p) *
      (q (TamePresentation.sigma p))⁻¹ = q (TamePresentation.tau p) ^ p := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  obtain ⟨he, hpe, hU, hV⟩ := primeToPeriod_wildAuxiliary_of_tame_relation p hp
    (q (TamePresentation.sigma p)) (q (TamePresentation.tau p)) hTame
  let act : MulAction D D :=
    { smul := fun t z => z * t⁻¹
      one_smul := fun z => by
        change z * (1 : D)⁻¹ = z
        rw [inv_one, mul_one]
      mul_smul := fun t u z => by
        change z * (t * u)⁻¹ = (z * u⁻¹) * t⁻¹
        rw [mul_inv_rev, mul_assoc] }
  let : MulAction D D := act
  have ht (t z : D) : @SMul.smul D D act.toSMul t⁻¹ z = z * MonoidHom.id D t := by
    change z * (t⁻¹)⁻¹ = z * t
    rw [inv_inv]
  let half := E.symm ((2 : ZMod p)⁻¹)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz))
  have hhalf : half + half = 1 := by
    apply E.injective
    rw [map_add, show E half = (2 : ZMod p)⁻¹ from E.apply_symm_apply _, map_one, ← two_mul]
    exact mul_inv_cancel₀ htwo
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let : TopologicalSpace W[half, D, D] := ⊥
  let : DiscreteTopology W[half, D, D] := ⟨rfl⟩
  let : Finite (W[half, D, D]) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace (Heisenberg half) := ⊥
  let : DiscreteTopology (Heisenberg half) := ⟨rfl⟩
  let : TopologicalSpace (Heisenberg (E half)) := ⊥
  let : DiscreteTopology (Heisenberg (E half)) := ⟨rfl⟩
  let U₀ := (q.comp (π.comp f)).toMonoidHom.ker
  let X₀ := (q.comp π).toMonoidHom.ker
  let u₀ : U →ₜ* U₀ :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let x₀ : X →ₜ* X₀ :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  obtain ⟨tr, hinj, htr⟩ := exists_injective_modelH2Trace_on_tamePreimage p hp h J s hs χ
    hχσ hχτ hh
  refine ⟨tr, hinj, ?_⟩
  intro a b
  let d (z : D) : R[p] := a z * Y b z - b z * Y a z
  obtain ⟨Φ, hSec, hproj, hZero, hOne, hrel⟩ := exists_relativeRegularHeisenbergLift p
    (half := half) h hh hhalf q (MonoidHom.id D) ht e he hpe hU hV a b
  obtain ⟨c₁, c₂, hfaces⟩ := exists_tamePreimage_faceCharacters p h q (MonoidHom.id D) ht
    Φ hproj d hrel
  let ψ := relativeTamePreimageEvaluation p h q (MonoidHom.id D) ht Φ hproj
  let m : Heisenberg half →ₜ* Heisenberg (E half) :=
    { toFun := fun x => ⟨E x.first, E x.second, E x.central⟩
      map_one' := by
        apply Heisenberg.ext <;> exact E.map_zero
      map_mul' := fun x y => by
        apply Heisenberg.ext
        · exact E.map_add _ _
        · exact E.map_add _ _
        · change E (x.central + y.central + half * (x.first * y.second - x.second * y.first)) =
            E x.central + E y.central + E half * (E x.first * E y.second - E x.second * E y.first)
          simp only [map_add, map_mul, map_sub]
      continuous_toFun := continuous_of_discreteTopology }
  let Θ := m.comp (ψ.comp u₀)
  let conv (c : X₀ →ₜ* Multiplicative (R[p])) : ContinuousH1ZMod (p := p) (G := X) :=
    { toFun := fun g => E (c (x₀ g.toMul)).toAdd
      map_zero' := by
        change E (c (x₀ 1)).toAdd = 0
        rw [map_one x₀, map_one c]
        exact E.map_zero
      map_add' := fun x y => by
        change E (c (x₀ (x.toMul * y.toMul))).toAdd = _
        simp only [map_mul, toAdd_mul, map_add]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun t : Multiplicative (R[p]) => E t.toAdd)).comp
          (c.continuous_toFun.comp x₀.continuous_toFun) }
  let α := conv c₁
  let β := conv c₂
  have hFirst (u : U) : (Θ u).first = α (Additive.ofMul (j u)) :=
    congrArg E (hfaces (u₀ u)).1.symm
  have hSecond (u : U) : (Θ u).second = β (Additive.ofMul (j u)) :=
    congrArg E (hfaces (u₀ u)).2.symm
  have hEval (t : Tame[p]) (u : U) (g : RelativeFree p) (v : D → Heisenberg half)
      (hg : Φ g = SemidirectProduct.inl v)
      (hu : (u : RelativeFree p) = relativeTameSection p t * g * (relativeTameSection p t)⁻¹) :
      ψ (u₀ u) = v (q t) := by
    change (Φ u.val).left 1 = _
    rw [hu, map_mul, map_mul, map_inv, hSec, hg, ← map_inv, ← SemidirectProduct.inl_aut]
    change v (@SMul.smul D D act.toSMul (q t)⁻¹ 1) = v (q t)
    rw [ht, one_mul, MonoidHom.id_apply]
  refine ⟨α, β, ?_, ?_, ?_⟩
  · intro t u hu
    have hψ : ψ (u₀ u) = 1 := by
      rcases hu with hu | hu
      · change (Φ u.val).left 1 = 1
        rw [hu, hSec]
        rfl
      · apply hEval t u _ (fun _ => 1) _ hu
        exact hZero.trans (map_one SemidirectProduct.inl).symm
    rw [← hFirst, ← hSecond]
    change E (ψ (u₀ u)).first = 0 ∧ E (ψ (u₀ u)).second = 0
    rw [hψ]
    exact ⟨E.map_zero, E.map_zero⟩
  · intro t u hu
    have hψ := hEval t u _ (fun z => ⟨a z, b z, 0⟩) hOne hu
    rw [← hFirst, ← hSecond]
    change E (ψ (u₀ u)).first = E (a (q t)) ∧ E (ψ (u₀ u)).second = E (b (q t))
    rw [hψ]
    exact ⟨rfl, rfl⟩
  · have hhalf' : E half + E half = 1 := by rw [← map_add, hhalf, map_one]
    obtain ⟨l, hl, hkernel⟩ := exists_cupCocycleLift_of_heisenbergLift hhalf' j α β Θ
      hFirst hSecond
    let z := continuousH1CupHomogeneousTwoCocycleLifted α β
    have hprofile : relatorKernelEvaluation p h J s (invariantKernelCharacterOfLift j z l hl) =
        fun t => E (d t) := by
      funext t
      rw [relatorKernelEvaluation_apply]
      let r := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
      let N := closedNormalClosure ({r} : Set (RelativeFree p))
      let n := relatorKernelEquiv p h J (MulAut.conjNormal (relativeTameSection p (s t))
        (⟨r, subset_closedNormalClosure _ (Set.mem_singleton _)⟩ : N))
      change (l n.val).left.down = _
      rw [hkernel _ (MonoidHom.mem_ker.mp n.property)]
      have hψ := hEval (s t) n.val r
        (fun x => Heisenberg.centralInclusion (Multiplicative.ofAdd (d x))) hrel rfl
      change E (ψ (u₀ n.val)).central = _
      rw [hψ]
      change E (d (q (s t))) = _
      rw [hs t]
    change tr (ContinuousCohomology.π (trivialZModPLifted p X) 2 z) =
      E (modelCharacterTrace χ₀ d)
    rw [htr z l hl, hprofile]
    let χR := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp χ
    have heχ : (Units.map E.toRingHom.toMonoidHom).comp χ₀ = χR := by
      apply MonoidHom.ext
      intro t
      apply Units.ext
      exact padic_toZModPow_one_congr p (χ t)
    change modelCharacterTrace χR (fun t => E (d t)) = E (modelCharacterTrace χ₀ d)
    rw [← heχ]
    change (∑ t : D, (↑(((Units.map E.toRingHom.toMonoidHom).comp χ₀) t)⁻¹ : ZMod p) *
      E (d t)) = E (∑ t : D, (↑(χ₀ t)⁻¹ : R[p]) * d t)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    change _ = E.toRingHom _
    rw [map_mul]
    rfl

end ActualTrace

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable {T Δ : Type*} [Group T] [Group Δ] [Finite T] [Finite Δ]
variable [TopologicalSpace T] [DiscreteTopology T] [MulAction T Δ]

local notation "R" => ZMod (p ^ depth)
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)
local notation "W[" half "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable {half : ZMod (p ^ depth)}
variable [TopologicalSpace (PermutationalWreathProduct (Heisenberg half) Δ T)]
  [Finite (PermutationalWreathProduct (Heisenberg half) Δ T)]
  [DiscreteTopology (PermutationalWreathProduct (Heisenberg half) Δ T)]

include hf in
/-- In the actual finite-extension relator the regular Heisenberg profiles give
the ordered determinant sum in either parity. The odd first term uses precisely
the two normalized averages and all four translates of the original auxiliary
word, including the chosen integers and the full inverse-character lift function. -/
theorem wildRelator_regularHeisenberg
    (hp : 2 < p) (hhalf : half + half = 1)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (χ : Δ →* Rˣ)
    (hβ : ∀ t, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (κ (q t)))⁻¹) : R))
    (A B : ℕ → Δ → R) (hA₀ : A 0 = 0) (hB₀ : B 0 = 0) :
    let σ := q (TamePresentation.sigma (p ^ f))
    let τ := q (TamePresentation.tau (p ^ f))
    let σ₂ := profinitePower σ π₂
    let τ₂ := profinitePower τ π₂
    let U := τ₂ ^ (p + 1)
    let V := σ₂ * τ₂ ^ a
    let W := σ₂ * τ₂ ^ b
    let Z := τ₂ ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers τ₂ ⊔ Subgroup.zpowers σ₂ : Subgroup T) * (p - 1)
    let ρ : T →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction.comp κ
    let P (t : T) (z : Δ → R) :=
      weightedInertiaAverage ρ (↑((χ (κ t))⁻¹) : R) (t ^ 2) N (N : R)⁻¹ z
    let Y (z : Δ → R) :=
      ρ U z + ρ V (P U z) + ρ W (P V (P U z)) + ρ Z (P V (P U z))
    let det (i j : ℕ) (z : Δ) := A i z * B j z - B i z * A j z
    let C (z : Δ) :=
      if n % 2 = 0 then
        ((List.range (n / 2)).map (fun j => det (2 * j + 1) (2 * j + 2) z)).sum
      else
        A 1 z * Y (B 1) z - B 1 z * Y (A 1) z +
          ((List.range ((n - 1) / 2)).map (fun j => det (2 * j + 2) (2 * j + 3) z)).sum
    wildRelator p f n depth g β a b
      (SemidirectProduct.inr σ : W[half]) (SemidirectProduct.inr τ)
      (fun i => SemidirectProduct.inl (fun z => (⟨A i z, B i z, 0⟩ : Heisenberg half))) =
        SemidirectProduct.inl
          (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (C z))) := by
  intro σ τ σ₂ τ₂ U V W Z N ρ P Y det C
  let E := Multiplicative (Δ → R) ⋊[multiplicativeLinearAction ρ] T
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let j : T →* W[half] := SemidirectProduct.inr
  let i : (Δ → Heisenberg half) →* W[half] := SemidirectProduct.inl
  let v (k : ℕ) (z : Δ) : Heisenberg half := ⟨A k z, B k z, 0⟩
  let x (k : ℕ) := i (v k)
  let y := wildAuxiliary p f β a b (j σ) (j τ) (x 1)
  have hProjection (c : Heisenberg half →* Multiplicative R) :
      y.right = 1 ∧ (fun z => (c (y.left z)).toAdd) = Y (fun z => (c (v 1 z)).toAdd) := by
    let base : (Δ → Heisenberg half) →* Multiplicative (Δ → R) :=
      { toFun := fun z => Multiplicative.ofAdd (fun t => (c (z t)).toAdd)
        map_one' := by
          apply Multiplicative.toAdd.injective
          funext z
          change (c 1).toAdd = 0
          rw [map_one]
          rfl
        map_mul' := fun z w => by
          apply Multiplicative.toAdd.injective
          funext t
          change (c (z t * w t)).toAdd = (c (z t)).toAdd + (c (w t)).toAdd
          rw [map_mul]
          rfl }
    let F : W[half] →ₜ* E :=
      ⟨SemidirectProduct.map base (MonoidHom.id T) (fun t => by
        apply MonoidHom.ext
        intro z
        apply Multiplicative.toAdd.injective
        funext u
        change (c (z (t⁻¹ • u))).toAdd = (c (z (u * κ t))).toAdd
        rw [hTranslate]), continuous_of_discreteTopology⟩
    have hFj (t : T) : F (j t) = (SemidirectProduct.inr t : E) := by
      apply SemidirectProduct.ext
      · change base 1 = 1
        rw [map_one]
      · rfl
    have hFx : F (x 1) = (SemidirectProduct.inl
        (Multiplicative.ofAdd (fun z => (c (v 1 z)).toAdd)) : E) := rfl
    have hF : F y =
        SemidirectProduct.inl (Multiplicative.ofAdd (Y (fun z => (c (v 1 z)).toAdd))) := by
      change F (wildAuxiliary p f β a b (j σ) (j τ) (x 1)) = _
      simp only [map_wildAuxiliary, hFj, hFx]
      exact wildAuxiliary_eq_weightedInertiaAverages p depth ρ hp f β a b q
        (χ.comp κ) hβ (fun z => (c (v 1 z)).toAdd)
    exact ⟨congrArg SemidirectProduct.right hF, congrArg (fun w : E => w.left.toAdd) hF⟩
  let c₁ : Heisenberg half →* Multiplicative R :=
    { toFun := fun w => Multiplicative.ofAdd w.first
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let c₂ : Heisenberg half →* Multiplicative R :=
    { toFun := fun w => Multiplicative.ofAdd w.second
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hyRight : y.right = 1 := (hProjection c₁).1
  have hy₁ : (fun z => (y.left z).first) = Y (A 1) := (hProjection c₁).2
  have hy₂ : (fun z => (y.left z).second) = Y (B 1) := (hProjection c₂).2
  have hy : y = i y.left := SemidirectProduct.ext rfl hyRight
  have hx₀ : x 0 = 1 := by
    have hv₀ : v 0 = 1 := by
      funext z
      change (⟨A 0 z, B 0 z, 0⟩ : Heisenberg half) = 1
      rw [congrFun hA₀ z, congrFun hB₀ z]
      rfl
    change i (v 0) = 1
    rw [hv₀, map_one]
  have hxPower : x 1 ^ (p ^ depth) = 1 := by
    have hvPower : v 1 ^ (p ^ depth) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    change (i (v 1)) ^ (p ^ depth) = 1
    rw [← map_pow, hvPower, map_one]
  have hNorm : normalizedWord p
      (fun m => (β (TamePresentation.tau (p ^ f) ^ m) : ℤ_[p])) 1 (j τ) 1 = 1 := by
    let jₜ : T →ₜ* W[half] := ⟨j, continuous_of_discreteTopology⟩
    let φ := jₜ.comp q
    have hnorm := congrArg φ (normalizedWord_one_tame p f hf
      (fun m => (β (TamePresentation.tau (p ^ f) ^ m) : ℤ_[p])) 1)
    rw [map_normalizedWord, map_one] at hnorm
    exact hnorm
  have hComm (v w : Δ → Heisenberg half) :
      commutatorWord (i v) (i w) = i (fun z => Heisenberg.centralInclusion
        (Multiplicative.ofAdd ((v z).first * (w z).second - (v z).second * (w z).first))) := by
    change i v * i w * (i v)⁻¹ * (i w)⁻¹ = _
    rw [← map_inv i, ← map_inv i, ← map_mul i, ← map_mul i, ← map_mul i]
    apply congrArg i
    funext z
    exact Heisenberg.commutator_eq hhalf (v z) (w z)
  have hPair (k l : ℕ) : commutatorWord (x k) (x l) =
      i (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (det k l z))) :=
    hComm (v k) (v l)
  have hOddPair : commutatorWord (x 1) y = i (fun z => Heisenberg.centralInclusion
      (Multiplicative.ofAdd (A 1 z * Y (B 1) z - B 1 z * Y (A 1) z))) := by
    rw [hy, hComm]
    apply congrArg i
    funext z
    change Heisenberg.centralInclusion
      (Multiplicative.ofAdd (A 1 z * (y.left z).second - B 1 z * (y.left z).first)) = _
    rw [congrFun hy₁ z, congrFun hy₂ z]
  have hProduct (L : List ℕ) (k l : ℕ → ℕ) :
      (L.map (fun t => commutatorWord (x (k t)) (x (l t)))).prod =
        i (fun z => Heisenberg.centralInclusion
          (Multiplicative.ofAdd ((L.map (fun t => det (k t) (l t) z)).sum))) := by
    induction L with
    | nil =>
      rw [List.map_nil, List.prod_nil]
      change 1 = i 1
      exact (map_one i).symm
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, hPair, ih, ← map_mul i]
      apply congrArg i
      funext z
      change Heisenberg.centralInclusion (Multiplicative.ofAdd (det (k t) (l t) z)) *
          Heisenberg.centralInclusion
            (Multiplicative.ofAdd ((L.map (fun u => det (k u) (l u) z)).sum)) = _
      rw [← map_mul Heisenberg.centralInclusion]
      rfl
  change wildRelator p f n depth g β a b (j σ) (j τ) x = _
  unfold wildRelator
  rw [hx₀, hNorm, hxPower]
  simp only [padicPower, one_profinitePower, mul_one, mul_inv_cancel, inv_one,
    one_mul]
  change commutatorProduct n x y = _
  unfold commutatorProduct
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn]
    simp only [C, ite_eq_left hn]
    change _ = i (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd
      (((List.range (n / 2)).map (fun j => det (2 * j + 1) (2 * j + 2) z)).sum)))
    exact hProduct (List.range (n / 2)) (fun j => 2 * j + 1) (fun j => 2 * j + 2)
  · rw [ite_eq_right hn, hOddPair, hProduct, ← map_mul i]
    apply congrArg i
    funext z
    change Heisenberg.centralInclusion (Multiplicative.ofAdd
        (A 1 z * Y (B 1) z - B 1 z * Y (A 1) z)) *
      Heisenberg.centralInclusion (Multiplicative.ofAdd
        (((List.range ((n - 1) / 2)).map (fun j => det (2 * j + 2) (2 * j + 3) z)).sum)) = _
    rw [← map_mul Heisenberg.centralInclusion]
    change Heisenberg.centralInclusion (Multiplicative.ofAdd _) =
      Heisenberg.centralInclusion (Multiplicative.ofAdd (C z))
    simp only [C, ite_eq_right hn, toAdd_ofAdd]

end JannsenWingberg.FiniteExtensionModel

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)
open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "Tame" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => Tame ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The relative tame section descends to the original tame section. -/
theorem fromRelativeFree_on_tameSection (t : Tame) :
    fromRelativeFree p f n depth g β a b (relativeTameSection p f n t) =
      tameSection p f n depth g β a b t := by
  let qF := fromRelativeFree p f n depth g β a b
  have hFrom (i : Generator n) : qF (relativeGenerator p f n i) =
      generator p f n depth g β a b i := fromRelativeFree_mk p f n depth g β a b _
  have he : qF.comp (relativeTameSection p f n) = tameSection p f n depth g β a b := by
    apply TamePresentation.hom_ext
    · change qF (relativeTameSection p f n (TamePresentation.sigma (p ^ f))) = _
      rw [relativeTameSection_sigma, hFrom, tameSection_frobenius]
    · change qF (relativeTameSection p f n (TamePresentation.tau (p ^ f))) = _
      rw [relativeTameSection_tau, hFrom, tameSection_inertia]
  exact DFunLike.congr_fun he t

/-- Descend both faces of a central wreath lift. The relator profile computes
the integral cup trace, and evaluating any lift gives the marked characters. -/
theorem exists_integralCup_of_wreathLift [Fintype Δ]
    (reps : Δ → Tame) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    {T : Type*} [Group T] [TopologicalSpace T] [T2Space T] [MulAction T Δ]
    (q : Tame →ₜ* T) (κ : T →* Δ) (hComp : ∀ t, κ (q t) = quotientProj J t)
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    {half : R} (hhalf : half + half = 1)
    [TopologicalSpace (PermutationalWreathProduct (Heisenberg half) Δ T)]
    [DiscreteTopology (PermutationalWreathProduct (Heisenberg half) Δ T)]
    (Θ : RelativeFree p f n →ₜ* PermutationalWreathProduct (Heisenberg half) Δ T)
    (hSec : ∀ t, (Θ (relativeTameSection p f n t)).right = q t)
    (hWild : ∀ i, (Θ (relativeGenerator p f n (.inr i))).right = 1)
    (c : Δ → R)
    (hcenter : Θ (relativeWildRelator p f n depth g β a b) = SemidirectProduct.inl
      (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (c z)))) :
    let π := tameProjection p f n depth g β a b hf
    let X := (markedPreimage π J).toSubgroup
    let qF := fromRelativeFree p f n depth g β a b
    let πF := π.comp qF
    let U := (markedPreimage πF J).toSubgroup
    let jF : U →ₜ* X := markedRestriction (πE := πF) (πG := π) qF rfl J
    ∀ tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R,
      (∀ (z : trivialZModPCocyclesLifted (p ^ depth) X 2) (l : U →ₜ* H2CocycleExtension z)
        (hl : (H2CocycleExtension.projection z).comp l = jF),
        tr (ContinuousCohomology.π (trivialZModPLifted (p ^ depth) X) 2 z) =
          modelCharacterTrace χ (relatorKernelEvaluation p f n depth hf g β a b J (p ^ depth) reps
            (invariantKernelCharacterOfLift jF z l hl))) →
      ∃ ν η : ContinuousH1ZMod (p := p ^ depth) (G := X),
        tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) ν η) =
          modelCharacterTrace χ c ∧
        ∀ (x : X) (y : RelativeFree p f n), qF y = x.val →
          ν (Additive.ofMul x) = ((Θ y).left 1).first ∧
          η (Additive.ofMul x) = ((Θ y).left 1).second := by
  intro π X qF πF U jF tr hTrace
  let W := PermutationalWreathProduct (Heisenberg half) Δ T
  let r₀ := relativeWildRelator p f n depth g β a b
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  let : TopologicalSpace (Heisenberg half) := ⊥
  let : DiscreteTopology (Heisenberg half) := ⟨rfl⟩
  have hFrom (i : Generator n) : qF (relativeGenerator p f n i) =
      generator p f n depth g β a b i := fromRelativeFree_mk p f n depth g β a b _
  let pr : W →ₜ* T := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hproj : ∀ z, (Θ z).right = q (π (qF z)) := by
    have he : pr.comp Θ = q.comp πF := by
      apply relativeHom_ext p f n
      intro i
      change (Θ (relativeGenerator p f n i)).right = q (π (qF (relativeGenerator p f n i)))
      rw [hFrom]
      cases i with
      | inl t =>
        cases t
        · rw [← relativeTameSection_sigma, hSec, tameProjection_frobenius]
        · rw [← relativeTameSection_tau, hSec, tameProjection_inertia]
      | inr i => rw [hWild, tameProjection_wild, map_one]
    exact DFunLike.congr_fun he
  let K := (κ.comp (q.comp π).toMonoidHom).ker
  obtain ⟨c₁, c₂, hfaces⟩ := exists_relatorQuotient_faceCharacters qF
    (fromRelativeFree_surjective p f n depth g β a b) r₀
    (fromRelativeFree_ker p f n depth g β a b) (q.comp π) κ
    hTranslate Θ hproj c hcenter
  let inclusion : X →ₜ* K :=
    { toFun := fun z => ⟨z.val, MonoidHom.mem_ker.mpr (by
        change κ (q (π z.val)) = 1
        rw [hComp]
        exact quotientProj_eq_one_iff.mpr z.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let ν := h1OfCharacter (c₁.comp inclusion)
  let η := h1OfCharacter (c₂.comp inclusion)
  have hFaces (z : U) : ν (Additive.ofMul (jF z)) = ((Θ z.val).left 1).first ∧
      η (Additive.ofMul (jF z)) = ((Θ z.val).left 1).second := by
    let u : K.comap qF.toMonoidHom := ⟨z.val, MonoidHom.mem_ker.mpr (by
      change κ (q (π (qF z.val))) = 1
      rw [hComp]
      exact quotientProj_eq_one_iff.mpr z.property)⟩
    exact hfaces u
  let θ : U →ₜ* Heisenberg half :=
    { toFun := fun z => (Θ z.val).left 1
      map_one' := by
        change (Θ 1).left 1 = 1
        rw [map_one]
        rfl
      map_mul' z z' := by
        have hz : κ (Θ z.val).right = 1 := by
          rw [hproj, hComp]
          exact quotientProj_eq_one_iff.mpr z.property
        change (Θ (z.val * z'.val)).left 1 = (Θ z.val).left 1 * (Θ z'.val).left 1
        rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hz, mul_one]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun z : W => z.left 1)).comp
          (Θ.continuous_toFun.comp continuous_subtypeVal) }
  obtain ⟨l, hl, hKernel⟩ := exists_cupCocycleLift_of_heisenbergLift hhalf jF ν η θ
    (fun z => (hFaces z).1.symm) (fun z => (hFaces z).2.symm)
  let zCup := continuousH1CupHomogeneousTwoCocycleLifted ν η
  have hConjCentral (t : Tame) :
      ((Θ (relativeTameSection p f n t * r₀ * (relativeTameSection p f n t)⁻¹)).left 1).central =
        c (quotientProj J t) := by
    rw [map_mul, map_mul, map_inv, hcenter, wreath_conj_central]
    change c ((Θ (relativeTameSection p f n t)).right⁻¹ • (1 : Δ)) = _
    rw [hSec, hTranslate, one_mul, hComp]
  have hProfile : relatorKernelEvaluation p f n depth hf g β a b J (p ^ depth) reps
      (invariantKernelCharacterOfLift jF zCup l hl) = c := by
    funext δ
    rw [relatorKernelEvaluation_apply]
    let N := closedNormalClosure ({r₀} : Set (RelativeFree p f n))
    let rN : N := ⟨r₀, subset_closedNormalClosure _ (Set.mem_singleton _)⟩
    let u := relatorKernelEquiv p f n depth hf g β a b J
      (MulAut.conjNormal (relativeTameSection p f n (reps δ)) rN)
    change (l u.val).left.down = c δ
    rw [hKernel _ (MonoidHom.mem_ker.mp u.property)]
    change ((Θ (relativeTameSection p f n (reps δ) * r₀ *
      (relativeTameSection p f n (reps δ))⁻¹)).left 1).central = _
    rw [hConjCentral, hReps δ]
  refine ⟨ν, η, (hTrace zCup l hl).trans (congrArg (modelCharacterTrace χ) hProfile), ?_⟩
  intro x y hy
  let u : U := ⟨y, by
    change π (qF y) ∈ J.toSubgroup
    rw [hy]
    exact x.property⟩
  have hu : jF u = x := Subtype.ext hy
  have he := hFaces u
  rwa [hu] at he

/-- The full model's actual degree-two trace evaluates all integral regular
cups by the ordered determinant sum of the original relator. The characters
have the prescribed profiles on every marked regular generator, and vanish on
the original tame section and every conjugate of the scalar wild generator. -/
theorem exists_integral_modelRegularCupTrace_on_tamePreimage
    (hp : 2 < p) [Fintype Δ]
    (reps : Δ → Tame) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ t : Tame, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R)) :
    let π := tameProjection p f n depth g β a b hf
    let X := (markedPreimage π J).toSubgroup
    let q := quotientProj J
    let σ₂ := profinitePower (q (TamePresentation.sigma (p ^ f))) π₂
    let τ₂ := profinitePower (q (TamePresentation.tau (p ^ f))) π₂
    let U₁ := τ₂ ^ (p + 1)
    let V₁ := σ₂ * τ₂ ^ a
    let W₁ := σ₂ * τ₂ ^ b
    let Z₁ := τ₂ ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers τ₂ ⊔ Subgroup.zpowers σ₂ : Subgroup Δ) * (p - 1)
    let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) :=
      characterRightTranslationAction.comp (MonoidHom.id Δ)
    let P (t : Δ) (z : Δ → R) :=
      weightedInertiaAverage ρ (↑((χ t)⁻¹) : R) (t ^ 2) N (N : R)⁻¹ z
    let Y (z : Δ → R) :=
      ρ U₁ z + ρ V₁ (P U₁ z) + ρ W₁ (P V₁ (P U₁ z)) + ρ Z₁ (P V₁ (P U₁ z))
    ∃ tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R,
      Function.Injective tr ∧ ∀ A B : Fin n → Δ → R,
      let A' (i : ℕ) : Δ → R := if hi : i < n + 1 then Fin.cases 0 A ⟨i, hi⟩ else 0
      let B' (i : ℕ) : Δ → R := if hi : i < n + 1 then Fin.cases 0 B ⟨i, hi⟩ else 0
      let det (i j : ℕ) (z : Δ) := A' i z * B' j z - B' i z * A' j z
      let C (z : Δ) :=
        if n % 2 = 0 then
          ((List.range (n / 2)).map (fun j => det (2 * j + 1) (2 * j + 2) z)).sum
        else
          A' 1 z * Y (B' 1) z - B' 1 z * Y (A' 1) z +
            ((List.range ((n - 1) / 2)).map (fun j => det (2 * j + 2) (2 * j + 3) z)).sum
      ∃ α η : ContinuousH1ZMod (p := p ^ depth) (G := X),
        (∀ (t : Tame) (x : X), x.val = tameSection p f n depth g β a b t →
          α (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = 0) ∧
        (∀ (t : Tame) (x : X), x.val = tameSection p f n depth g β a b t *
            generator p f n depth g β a b (.inr 0) *
              (tameSection p f n depth g β a b t)⁻¹ →
          α (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = 0) ∧
        (∀ (i : Fin n) (t : Tame) (x : X),
          x.val = tameSection p f n depth g β a b t *
            generator p f n depth g β a b (.inr i.succ) *
              (tameSection p f n depth g β a b t)⁻¹ →
          α (Additive.ofMul x) = A i (q t) ∧ η (Additive.ofMul x) = B i (q t)) ∧
        tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) α η) =
          modelCharacterTrace χ C := by
  classical
  intro π X q σ₂ τ₂ U₁ V₁ W₁ Z₁ N ρ P Y
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  have hβτ (j : ℕ) : PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (q (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j := by
    rw [hβ, map_pow, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨tr, htr, hTrace⟩ := exists_injective_modelH2_primePower_trace_on_tamePreimage
    p hp f n depth depth hf le_rfl g β a b J reps hReps χ hχσ hχτ hβτ
  refine ⟨tr, htr, ?_⟩
  intro A B A' B' det C
  let act : MulAction Δ Δ :=
    { smul := fun t z => z * t⁻¹
      one_smul := fun z => by
        change z * (1 : Δ)⁻¹ = z
        rw [inv_one, mul_one]
      mul_smul := fun t u z => by
        change z * (t * u)⁻¹ = (z * u⁻¹) * t⁻¹
        rw [mul_inv_rev, mul_assoc] }
  have ht (t z : Δ) : @SMul.smul Δ Δ act.toSMul t⁻¹ z = z * t := by
    change z * (t⁻¹)⁻¹ = z * t
    rw [inv_inv]
  let half : R := (2 : R)⁻¹
  have hOdd : Odd (p ^ depth) :=
    ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)).pow
  have hhalf : half + half = 1 := by
    change (2 : R)⁻¹ + (2 : R)⁻¹ = 1
    rw [← two_mul]
    exact ZMod.coe_mul_inv_eq_one 2 hOdd.coprime_two_left
  let W := PermutationalWreathProduct (Heisenberg half) Δ Δ
  let : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  let : NeZero (1 * p ^ depth) := ⟨(mul_pos (by decide) (pow_pos
    (Fact.out : p.Prime).pos depth)).ne'⟩
  let d : Δ →* Multiplicative (ZMod (1 * p ^ depth)) := 1
  let index : Δ → Fin 1 := fun _ => 0
  have hindex (t z : Δ) : index (t⁻¹ • z) =
      unramifiedShift 1 (p ^ depth) (d t).toAdd (index z) := Subsingleton.elim _ _
  let profile (i : Fin (n + 1)) (z : Δ) : Heisenberg half :=
    ⟨Fin.cases 0 A i z, Fin.cases 0 B i z, 0⟩
  obtain ⟨Θ, hSec, hWild⟩ :=
    exists_relativeFreeLift_unramifiedCarry p f n depth q d index hindex profile
  have hSecEval (t : Tame) : Θ (relativeTameSection p f n t) =
      (SemidirectProduct.inr (q t) : W) := by
    exact (DFunLike.congr_fun hSec t).trans
      (unramifiedCarryWreathSection_of_degree_zero d index hindex (q t) rfl)
  let qF := fromRelativeFree p f n depth g β a b
  have hFrom (i : Generator n) : qF (relativeGenerator p f n i) =
      generator p f n depth g β a b i := fromRelativeFree_mk p f n depth g β a b _
  have hFromSection (t : Tame) : qF (relativeTameSection p f n t) =
      tameSection p f n depth g β a b t :=
    fromRelativeFree_on_tameSection p f n depth g β a b t
  have hA₀ : A' 0 = 0 := by
    dsimp only [A']
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hB₀ : B' 0 = 0 := by
    dsimp only [B']
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hSeq : (fun i => Θ (wildSequence n (relativeGenerator p f n) i)) =
      fun i => (SemidirectProduct.inl
        (fun z => (⟨A' i z, B' i z, 0⟩ : Heisenberg half)) : W) := by
    funext i
    by_cases hi : i < n + 1
    · rw [wildSequence_of_lt n _ i hi, hWild]
      simp only [A', B', dite_eq_left hi]
      rfl
    · rw [wildSequence, dite_eq_right hi, map_one]
      simp only [A', B', dite_eq_right hi, Pi.zero_apply]
      rfl
  let r₀ := relativeWildRelator p f n depth g β a b
  have hcenter : Θ r₀ = SemidirectProduct.inl
      (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (C z))) := by
    dsimp only [r₀]
    rw [relativeWildRelator_eq, map_wildRelator, hSeq,
      ← relativeTameSection_sigma, ← relativeTameSection_tau, hSecEval, hSecEval]
    exact wildRelator_regularHeisenberg p f n depth hf g β a b hp hhalf q
      (MonoidHom.id Δ) ht χ hβ A' B' hA₀ hB₀
  obtain ⟨α, η, hCup, hEval⟩ := exists_integralCup_of_wreathLift p f n depth hf g β a b J
    reps hReps χ q (MonoidHom.id Δ) (fun _ => rfl) ht hhalf Θ
    (fun t => by rw [hSecEval]; rfl) (fun i => by rw [hWild]; rfl) C hcenter tr hTrace
  have hConjEval (i : Fin (n + 1)) (t : Tame) (x : X)
      (hx : x.val = tameSection p f n depth g β a b t *
        generator p f n depth g β a b (.inr i) *
          (tameSection p f n depth g β a b t)⁻¹) :
      α (Additive.ofMul x) = Fin.cases 0 A i (q t) ∧
        η (Additive.ofMul x) = Fin.cases 0 B i (q t) := by
    let y := relativeTameSection p f n t
    have hy : qF (y * relativeGenerator p f n (.inr i) * y⁻¹) = x.val := by
      rw [map_mul, map_mul, map_inv, hFromSection, hFrom, hx]
    have he := hEval x (y * relativeGenerator p f n (.inr i) * y⁻¹) hy
    rw [map_mul, map_mul, map_inv, hSecEval, hWild, ← map_inv,
      ← SemidirectProduct.inl_aut] at he
    change α (Additive.ofMul x) = (profile i
        (@SMul.smul Δ Δ act.toSMul (q t)⁻¹ 1)).first ∧
      η (Additive.ofMul x) = (profile i
        (@SMul.smul Δ Δ act.toSMul (q t)⁻¹ 1)).second at he
    rwa [ht, one_mul] at he
  refine ⟨α, η, ?_, ?_, ?_, hCup⟩
  · intro t x hx
    have he := hEval x (relativeTameSection p f n t) ((hFromSection t).trans hx.symm)
    rw [hSecEval] at he
    exact he
  · intro t x hx
    exact hConjEval 0 t x hx
  · intro i t x hx
    exact hConjEval i.succ t x hx

end JannsenWingberg.FiniteExtensionModel
