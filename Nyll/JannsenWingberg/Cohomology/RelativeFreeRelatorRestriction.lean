/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Presentation.RelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame

/-! # Realizing restrictions on the wild relator of the relative free source -/

@[expose] public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Presentations ProCGroups.ProC
open scoped BigOperators

private theorem regularAverage_eq_weightedCharacterAverage {R : Type*} {Δ : Type*}
    [CommRing R] [Group Δ] (τ : Δ) (hτ : IsOfFinOrder τ) [Fintype (Subgroup.zpowers τ)]
    (χ : Δ →* Rˣ) (k : R) (a : Δ → R) :
    weightedInertiaAverage characterRightTranslationAction (↑(χ τ)⁻¹ : R) τ (orderOf τ) k a =
      weightedCharacterAverage (Subgroup.zpowers τ) k χ a := by
  funext t
  rw [weightedCharacterAverage_apply]
  simp only [weightedInertiaAverage, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply congrArg (k * ·)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (finEquivZPowers hτ)
  intro j
  rw [finEquivZPowers_apply]
  change ((↑(χ τ)⁻¹ : R) ^ (j : ℕ)) * a (t * τ ^ (j : ℕ)) =
    (↑(χ (τ ^ (j : ℕ)))⁻¹ : R) * a (t * τ ^ (j : ℕ))
  rw [map_pow, ← inv_pow, Units.val_pow_eq_pow_val]

variable (p s : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- Every value of the model character operator is the restriction of an ambient character on the
actual relative free preimage of the finite tame stage, evaluated on the marked relator orbit. -/
theorem exists_cofinal_relator_restriction
    (κ : TamePresentation.Carrier p →ₜ* Δ)
    [Fintype (Subgroup.zpowers (κ (TamePresentation.tau p)))]
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (k : ZMod (p ^ s)) (hk : k * (orderOf (κ (TamePresentation.tau p)) : ZMod (p ^ s)) = 1)
    (a : Δ → ZMod (p ^ s)) :
    let U := (κ.comp ((tameProjection p h).comp (fromRelativeFree p h))).toMonoidHom.ker
    let χR := (Units.map (PadicInt.toZModPow s (p := p)).toMonoidHom).comp χ
    ∃ (c : U →ₜ* Multiplicative (ZMod (p ^ s))) (r : U),
      r.val = ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h) ∧
      ∀ t : TamePresentation.Carrier p,
        (c (MulAut.conjNormal (relativeTameSection p t) r)).toAdd =
          modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau p)))
            k χR (κ (TamePresentation.sigma p)) a (κ t) := by
  intro U χR
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ s)
  let B := Δ → R
  let A := Multiplicative B
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let σ := κ (TamePresentation.sigma p)
  let τ := κ (TamePresentation.tau p)
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : A →* E := SemidirectProduct.inl
  let π : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let x : E := inl (Multiplicative.ofAdd a)
  have hTame : σ * τ * σ⁻¹ = τ ^ p := by
    change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  let g : Generator → E
    | .frobenius => inr σ
    | .inertia => inr τ
    | .wildZero => x
    | .wildOne => 1
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    apply (TamePresentation.relator_eq_one_iff p _ _).2
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hTame]
  let N := closedNormalClosure {g .wildZero, g .wildOne}
  have hN : N ≤ π.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal π.isClosed_ker
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact MonoidHom.mem_ker.mpr (show x.right = 1 from rfl)
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact MonoidHom.mem_ker.mpr (map_one π)
  have hP : IsPGroup p N := by
    intro z
    use s
    apply Subtype.ext
    change z.val ^ (p ^ s) = 1
    have hz := MonoidHom.mem_ker.mp (hN z.property)
    have hzinl : z.val = inl z.val.left := SemidirectProduct.ext rfl hz
    rw [hzinl, ← map_pow]
    change inl (Multiplicative.ofAdd ((p ^ s) • z.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro V
    exact ⟨inferInstance, hP.to_quotient (V : Subgroup N)⟩
  let F := relativeLift p g ht hw
  have hF (i : Generator) : F (relativeGenerator p i) = g i :=
    relativeLift_generator p g ht hw i
  have hModel (i : Generator) : fromRelativeFree p h (relativeGenerator p i) = generator p h i :=
    fromRelativeFree_mk p h _
  have hMark : π.comp F = κ.comp ((tameProjection p h).comp (fromRelativeFree p h)) := by
    apply relativeHom_ext p
    intro i
    change π (F (relativeGenerator p i)) =
      κ (tameProjection p h (fromRelativeFree p h (relativeGenerator p i)))
    rw [hF, hModel]
    cases i
    · rw [tameProjection_frobenius]
      rfl
    · rw [tameProjection_inertia]
      rfl
    · rw [tameProjection_wildZero, map_one]
      rfl
    · rw [tameProjection_wildOne]
      change π 1 = κ 1
      rw [map_one, map_one]
  let ι : Δ →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (relativeTameSection p) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (relativeTameSection p (TamePresentation.sigma p)) = inr σ
      rw [relativeTameSection_sigma, hF]
    · change F (relativeTameSection p (TamePresentation.tau p)) = inr τ
      rw [relativeTameSection_tau, hF]
  have hRight (z : U) : (F z.val).right = 1 := by
    change (π.comp F) z.val = 1
    rw [hMark]
    exact MonoidHom.mem_ker.mp z.property
  let c : U →ₜ* Multiplicative R :=
    { toFun := fun z => Multiplicative.ofAdd ((F z.val).left.toAdd 1)
      continuous_toFun := by
        have hEval : Continuous (fun e : E => Multiplicative.ofAdd (e.left.toAdd 1)) :=
          continuous_of_discreteTopology
        exact hEval.comp (F.continuous_toFun.comp continuous_subtypeVal)
      map_one' := by
        change Multiplicative.ofAdd ((F 1).left.toAdd 1) = 1
        rw [map_one]
        rfl
      map_mul' z w := by
        change Multiplicative.ofAdd ((F (z.val * w.val)).left.toAdd 1) =
          Multiplicative.ofAdd ((F z.val).left.toAdd 1 + (F w.val).left.toAdd 1)
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply]
        rfl }
  let q := ProPResidual.mk p wild {freeTameRelator p}
  let r₀ := q (freeWildRelator p h)
  have hr₀ : r₀ ∈ (fromRelativeFree p h).toMonoidHom.ker := by
    rw [fromRelativeFree_ker]
    exact subset_closedNormalClosure _ (Set.mem_singleton _)
  let r : U := ⟨r₀, MonoidHom.mem_ker.mpr (by
    change κ (tameProjection p h (fromRelativeFree p h r₀)) = 1
    rw [show fromRelativeFree p h r₀ = 1 from MonoidHom.mem_ker.mp hr₀, map_one, map_one])⟩
  have hRel : F r₀ = wildRelator p h (inr σ) (inr τ) x 1 := by
    have hWord : r₀ = wildRelator p h (relativeGenerator p .frobenius)
        (relativeGenerator p .inertia) (relativeGenerator p .wildZero)
        (relativeGenerator p .wildOne) := map_wildRelator p q h _ _ _ _
    rw [hWord, map_wildRelator, hF, hF, hF, hF]
  let e := orderOf τ
  have hpe : ¬ p ∣ e :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) hTame).symm
  have heτ : τ ^ e = 1 := pow_orderOf_eq_one τ
  have heh : h ^ e = 1 := by
    rw [← hχτ]
    change χ τ ^ e = 1
    rw [← map_pow, heτ, map_one]
  let red : ℤ_[p] →+* R := PadicInt.toZModPow s
  let u := (isUnit_padic_natCast p e hpe).unit
  let k₀ := red (↑u⁻¹ : ℤ_[p])
  have hu : (↑u⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
    (congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (isUnit_padic_natCast p e hpe).unit_spec.symm).trans
      (Units.inv_mul u)
  have hk₀ : k₀ * (e : R) = 1 := by
    change red (↑u⁻¹ : ℤ_[p]) * (e : R) = 1
    rw [← map_natCast red, ← map_mul, hu, map_one]
  have hkEq : k₀ = k := by
    calc
      k₀ = k₀ * (k * (e : R)) := by rw [hk, mul_one]
      _ = k * (k₀ * (e : R)) := mul_left_comm _ _ _
      _ = k := by rw [hk₀, mul_one]
  have hβ : red (↑h⁻¹ : ℤ_[p]) = (↑(χR τ)⁻¹ : R) := by
    change red (↑h⁻¹ : ℤ_[p]) = (↑((Units.map red.toMonoidHom (χ τ))⁻¹) : R)
    rw [← map_inv, show χ τ = h from hχτ]
    rfl
  have hχRσ : χR σ = 1 := by
    change Units.map red.toMonoidHom (χ σ) = 1
    rw [show χ σ = 1 from hχσ, map_one]
  let avg := weightedCharacterAverage (Subgroup.zpowers τ) k χR a
  let D := modelCharacterOperator (Subgroup.zpowers τ) k χR σ a
  have hAngle : angleWord p h x (inr τ) = inl (Multiplicative.ofAdd avg) := by
    have hEval := angleWord_eq_weightedInertiaAverage p s ρ h τ a e
      (orderOf_pos τ) hpe heτ hh heh
    have hAvg : weightedInertiaAverage ρ (red (↑h⁻¹ : ℤ_[p])) τ e k₀ a = avg := by
      rw [hkEq, hβ]
      exact regularAverage_eq_weightedCharacterAverage τ (isOfFinOrder_of_finite τ) χR k a
    exact hEval.trans (congrArg (fun b : B => inl (Multiplicative.ofAdd b)) hAvg)
  have hConj : inr σ * x * (inr σ)⁻¹ = inl (Multiplicative.ofAdd (ρ σ a)) := by
    rw [← map_inv]
    exact (SemidirectProduct.inl_aut σ (Multiplicative.ofAdd a)).symm
  have hD : D = avg - ρ σ a := by
    change (χR σ : R) • avg - characterRightTranslation σ a = avg - ρ σ a
    rw [hχRσ, Units.val_one, one_smul]
    rfl
  have hRelImg : F r₀ = inl (Multiplicative.ofAdd D) := by
    rw [hRel]
    simp only [wildRelator, hConj, hAngle, one_pow, one_mul, inv_one, mul_one, mul_inv_cancel]
    rw [← map_inv, ← map_mul, hD]
    apply congrArg inl
    change Multiplicative.ofAdd (-(ρ σ a) + avg) = Multiplicative.ofAdd (avg - ρ σ a)
    rw [sub_eq_add_neg, add_comm]
  refine ⟨c, r, rfl, fun t => ?_⟩
  have hSec : F (relativeTameSection p t) = inr (κ t) := DFunLike.congr_fun hSection t
  change (F (relativeTameSection p t * r₀ * (relativeTameSection p t)⁻¹)).left.toAdd 1 = D (κ t)
  rw [map_mul, map_mul, map_inv, hSec, hRelImg, ← map_inv, ← SemidirectProduct.inl_aut]
  change D (1 * κ t) = D (κ t)
  rw [one_mul]

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

/-- Every character-operator profile is the actual restriction of a character
on the relative free preimage. The coefficient exponent is independent of the
depth in the full displayed relation; all other wild generators are sent to one. -/
theorem exists_cofinal_relator_restriction
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ)
    [Fintype (Subgroup.zpowers (κ (TamePresentation.tau (p ^ f))))]
    (χ : Δ →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j)
    (invOrder : ZMod (p ^ k))
    (hOrder : invOrder * (orderOf (κ (TamePresentation.tau (p ^ f))) : ZMod (p ^ k)) = 1)
    (v : Δ → ZMod (p ^ k)) :
    let q := fromRelativeFree p f n depth g β a b
    let π := tameProjection p f n depth g β a b hf
    let U := (κ.comp (π.comp q)).toMonoidHom.ker
    ∃ (c : U →ₜ* Multiplicative (ZMod (p ^ k))) (r : U),
      r.val = relativeWildRelator p f n depth g β a b ∧
      ∀ t : TamePresentation.Carrier (p ^ f),
        (c (MulAut.conjNormal (relativeTameSection p f n t) r)).toAdd =
          modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau (p ^ f))))
            invOrder χ (κ (TamePresentation.sigma (p ^ f))) v (κ t) := by
  classical
  intro q π U
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ k)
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
  let πE : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let z (i : Fin (n + 1)) : B := if i = 0 then v else 0
  let zN (i : ℕ) : B := if hi : i < n + 1 then z ⟨i, hi⟩ else 0
  let w : Generator n → E
    | .inl .frobenius => inr σ
    | .inl .inertia => inr τ
    | .inr i => inl (Multiplicative.ofAdd (z i))
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change κ (TamePresentation.sigma (p ^ f)) * κ (TamePresentation.tau (p ^ f)) *
      (κ (TamePresentation.sigma (p ^ f)))⁻¹ = κ (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have ht : TamePresentation.relator (p ^ f) (w (.inl .frobenius))
      (w (.inl .inertia)) = 1 := by
    apply (TamePresentation.relator_eq_one_iff (p ^ f) _ _).mpr
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hTame]
  let N := closedNormalClosure (Set.range (fun i : Fin (n + 1) => w (.inr i)))
  have hN : N ≤ πE.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal πE.isClosed_ker
    rintro _ ⟨i, rfl⟩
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
    intro V
    exact ⟨inferInstance, hP.to_quotient (V : Subgroup N)⟩
  let F := relativeLift p f n w ht hw
  have hF (i : Generator n) : F (relativeGenerator p f n i) = w i :=
    relativeLift_generator p f n w ht hw i
  have hModel (i : Generator n) :
      q (relativeGenerator p f n i) = generator p f n depth g β a b i :=
    fromRelativeFree_mk p f n depth g β a b _
  have hMark : πE.comp F = κ.comp (π.comp q) := by
    apply relativeHom_ext p f n
    intro i
    change πE (F (relativeGenerator p f n i)) = κ (π (q (relativeGenerator p f n i)))
    rw [hF, hModel]
    cases i with
    | inl i =>
        cases i
        · rw [tameProjection_frobenius]
          rfl
        · rw [tameProjection_inertia]
          rfl
    | inr i =>
        rw [tameProjection_wild, map_one]
        rfl
  let ι : Δ →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (relativeTameSection p f n) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (relativeTameSection p f n (TamePresentation.sigma (p ^ f))) = inr σ
      rw [relativeTameSection_sigma, hF]
    · change F (relativeTameSection p f n (TamePresentation.tau (p ^ f))) = inr τ
      rw [relativeTameSection_tau, hF]
  have hRight (y : U) : (F y.val).right = 1 := by
    change (πE.comp F) y.val = 1
    rw [hMark]
    exact MonoidHom.mem_ker.mp y.property
  let c : U →ₜ* Multiplicative R :=
    { toFun := fun y => Multiplicative.ofAdd ((F y.val).left.toAdd 1)
      continuous_toFun := by
        have hEval : Continuous (fun e : E => Multiplicative.ofAdd (e.left.toAdd 1)) :=
          continuous_of_discreteTopology
        exact hEval.comp (F.continuous_toFun.comp continuous_subtypeVal)
      map_one' := by
        change Multiplicative.ofAdd ((F 1).left.toAdd 1) = 1
        rw [map_one]
        rfl
      map_mul' y u := by
        change Multiplicative.ofAdd ((F (y.val * u.val)).left.toAdd 1) =
          Multiplicative.ofAdd ((F y.val).left.toAdd 1 + (F u.val).left.toAdd 1)
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply]
        rfl }
  let r₀ := relativeWildRelator p f n depth g β a b
  have hr₀ : r₀ ∈ q.toMonoidHom.ker := by
    rw [fromRelativeFree_ker]
    exact subset_closedNormalClosure _ (Set.mem_singleton _)
  let r : U := ⟨r₀, MonoidHom.mem_ker.mpr (by
    change κ (π (q r₀)) = 1
    rw [show q r₀ = 1 from MonoidHom.mem_ker.mp hr₀, map_one, map_one])⟩
  have hSeq : wildSequence n w = fun i => inl (Multiplicative.ofAdd (zN i)) := by
    funext i
    unfold wildSequence zN
    split_ifs <;> rfl
  have hZero : zN 0 = v := by
    dsimp only [zN]
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    change (if (0 : Fin (n + 1)) = 0 then v else 0) = v
    exact ite_eq_left rfl
  have hOne : zN 1 = 0 := by
    dsimp only [zN]
    split_ifs with hi
    · change (if (⟨1, hi⟩ : Fin (n + 1)) = 0 then v else 0) = 0
      exact ite_eq_right (fun h => Nat.one_ne_zero (congrArg Fin.val h))
    · rfl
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
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans
        (Units.inv_mul eu.unit)
    change PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p]) *
      (orderOf τ : ZMod (p ^ k)) = 1
    rw [← map_natCast (PadicInt.toZModPow k), ← map_mul, hu, map_one]
  have hInv : invE = invOrder := by
    calc
      invE = invE * (invOrder * (orderOf τ : R)) := by rw [hOrder, mul_one]
      _ = invOrder * (invE * (orderOf τ : R)) := mul_left_comm _ _ _
      _ = invOrder := by rw [hE, mul_one]
  let D := modelCharacterOperator (Subgroup.zpowers τ) invOrder χ σ v
  have hRelImg : F r₀ = inl (Multiplicative.ofAdd D) := by
    rw [relativeLift_relativeWildRelator, hSeq]
    change wildRelator p f n depth g β a b (inr σ) (inr τ)
      (fun i => inl (Multiplicative.ofAdd (zN i))) = inl (Multiplicative.ofAdd D)
    rw [wildRelator_eq_inl_weightedInertiaAverage p k ρ hp f n depth g β a b σ τ hTame
      zN cτ hβ (orderOf τ) (orderOf_pos τ) hpe (pow_orderOf_eq_one τ) hcm hce]
    change inl (Multiplicative.ofAdd
      (PadicInt.toZModPow k (g : ℤ_[p]) •
        weightedInertiaAverage ρ cτ τ (orderOf τ) invE (zN 0) -
        ρ σ (zN 0) + (p ^ depth) • zN 1)) = inl (Multiplicative.ofAdd D)
    rw [hZero, hOne, smul_zero, add_zero, hInv]
    rw [Model.regularAverage_eq_weightedCharacterAverage τ
      (isOfFinOrder_of_finite τ) χ invOrder v, ← hχσ]
    rfl
  refine ⟨c, r, rfl, fun t => ?_⟩
  have hSec : F (relativeTameSection p f n t) = inr (κ t) := DFunLike.congr_fun hSection t
  change (F (relativeTameSection p f n t * r₀ *
    (relativeTameSection p f n t)⁻¹)).left.toAdd 1 = D (κ t)
  rw [map_mul, map_mul, map_inv, hSec, hRelImg, ← map_inv, ← SemidirectProduct.inl_aut]
  change D (1 * κ t) = D (κ t)
  rw [one_mul]

end JannsenWingberg.FiniteExtensionModel
