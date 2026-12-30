/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
public import Nyll.JannsenWingberg.Cohomology.ModelCohomology
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame
public import Nyll.JannsenWingberg.Presentation.ModelTame

/-!
# The regular characters of cofinal model subgroups

Every scalar function on a finite tame quotient occurs as the values of
an actual mod-`p` character on the tame conjugates of the second wild
generator. The proof uses the right regular action and the exact
vanishing of the auxiliary word in the tame quotient.
-/

@[expose] public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Presentations ProCGroups.ProC
open scoped commutatorElement

private theorem wildRelator_one_left_eq_one {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G]
    (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ) (σ τ x : G)
    (hAngle : angleWord p h 1 τ = 1) (hXP : x ^ p = 1)
    (hComm : ⁅x, wildAuxiliary p h σ τ x⁆ = 1) :
    wildRelator p h σ τ 1 x = 1 := by
  rw [commutatorElement_def] at hComm
  simp only [wildRelator, hAngle, hXP, hComm, mul_one, mul_inv_cancel, inv_one]

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The regular wild coordinate of the cofinal degree-one character space is
unrestricted. The character vanishes on the tame section and on every
tame conjugate of the first wild generator. -/
theorem exists_cofinal_regular_character (hp : 2 < p)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (a : Δ → ZMod p) :
    let K := (κ.comp (tameProjection p h)).toMonoidHom.ker
    ∃ (c : K →ₜ* Multiplicative (ZMod p)) (x₀ x₁ : K),
      x₀.val = generator p h .wildZero ∧ x₁.val = generator p h .wildOne ∧
      (∀ t : TamePresentation.Carrier p,
        (c (MulAut.conjNormal (tameSection p h t) x₀)).toAdd = 0 ∧
        (c (MulAut.conjNormal (tameSection p h t) x₁)).toAdd = a (κ t)) ∧
      ∀ z : K, (∃ t, z.val = tameSection p h t) → (c z).toAdd = 0 := by
  intro K
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let R := ZMod p
  let B := Δ → R
  let A := Multiplicative B
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let σ := κ (TamePresentation.sigma p)
  let τ := κ (TamePresentation.tau p)
  have hTame : σ * τ * σ⁻¹ = τ ^ p := by
    change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : A →* E := SemidirectProduct.inl
  let x : E := inl (Multiplicative.ofAdd a)
  let π : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hAngle : angleWord p h 1 (inr τ) = 1 := by
    have hpe : ¬ p ∣ orderOf τ :=
      (Fact.out : p.Prime).coprime_iff_not_dvd.mp
        (orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) hTame).symm
    have hpow : (inr τ) ^ orderOf τ = 1 := by
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    rw [angleWord_one, normExponent]
    rw [profinitePower_eq_one_of_reduction_eq_zero _ (orderOf_pos τ) hpow
      (zHatReduction_primeExponent_eq_zero ⟨p, Fact.out⟩ (orderOf_pos τ) hpe _), one_pow]
  have hXP : x ^ p = 1 := by
    change (inl (Multiplicative.ofAdd a)) ^ p = 1
    rw [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self,
      zero_smul, ofAdd_zero, map_one]
  let y := wildAuxiliary p h (inr σ) (inr τ) x
  have hY : y = inl y.left := by
    have hleft : y.left = (inl y.left).left := rfl
    apply SemidirectProduct.ext hleft
    change π (wildAuxiliary p h (inr σ) (inr τ) x) = 1
    rw [map_wildAuxiliary]
    change wildAuxiliary p h σ τ 1 = 1
    exact wildAuxiliary_one_of_tame_relation p hp h σ τ hTame
  have hComm : ⁅x, y⁆ = 1 := by
    apply commutatorElement_eq_one_iff_commute.mpr
    rw [hY]
    exact (Commute.all (Multiplicative.ofAdd a) y.left).map inl
  let g : Generator → E
    | .frobenius => inr σ
    | .inertia => inr τ
    | .wildZero => 1
    | .wildOne => x
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    apply (TamePresentation.relator_eq_one_iff p _ _).2
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hTame]
  have hr : wildRelator p h (g .frobenius) (g .inertia) (g .wildZero) (g .wildOne) = 1 := by
    exact wildRelator_one_left_eq_one p h (inr σ) (inr τ) x hAngle hXP hComm
  let N := closedNormalClosure (insert (g .wildZero) (Set.singleton (g .wildOne)))
  have hN : N ≤ π.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal
    · exact π.isClosed_ker
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact MonoidHom.mem_ker.mpr (map_one π)
      · rcases Set.mem_singleton_iff.mp hz with rfl
        apply MonoidHom.mem_ker.mpr
        change x.right = 1
        rfl
  have hP : IsPGroup p N := by
    intro z
    use 1
    apply Subtype.ext
    change z.val ^ (p ^ 1) = 1
    have hz := MonoidHom.mem_ker.mp (hN z.property)
    have hzinl : z.val = inl z.val.left :=
      SemidirectProduct.ext rfl hz
    rw [hzinl, ← map_pow, pow_one]
    change inl (Multiplicative.ofAdd (p • z.val.left.toAdd)) = 1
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
    · rw [tameProjection_wildZero]
      change π 1 = κ 1
      rw [map_one, map_one]
    · rw [tameProjection_wildOne, map_one]
      rfl
  let ι : Δ →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (tameSection p h) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (tameSection p h (TamePresentation.sigma p)) = inr σ
      rw [tameSection_frobenius, hF]
    · change F (tameSection p h (TamePresentation.tau p)) = inr τ
      rw [tameSection_inertia, hF]
  have hSection_apply (t : TamePresentation.Carrier p) :
      F (tameSection p h t) = inr (κ t) :=
    DFunLike.congr_fun hSection t
  have hRight (z : K) : (F z.val).right = 1 := by
    change (π.comp F) z.val = 1
    rw [hMark]
    exact MonoidHom.mem_ker.mp z.property
  let c : K →ₜ* Multiplicative R :=
    { toFun := fun z => Multiplicative.ofAdd ((F z.val).left.toAdd 1)
      continuous_toFun := by
        have hleft : Continuous (fun e : E => Multiplicative.ofAdd (e.left.toAdd 1)) :=
          continuous_of_discreteTopology
        exact hleft.comp (F.continuous_toFun.comp continuous_subtypeVal)
      map_one' := by
        change Multiplicative.ofAdd ((F 1).left.toAdd 1) = 1
        rw [map_one]
        rfl
      map_mul' z w := by
        change Multiplicative.ofAdd ((F (z.val * w.val)).left.toAdd 1) =
          Multiplicative.ofAdd ((F z.val).left.toAdd 1 + (F w.val).left.toAdd 1)
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply]
        rfl }
  let x₀ : K := ⟨generator p h .wildZero, MonoidHom.mem_ker.mpr (by
    change κ (tameProjection p h _) = 1
    rw [tameProjection_wildZero, map_one])⟩
  let x₁ : K := ⟨generator p h .wildOne, MonoidHom.mem_ker.mpr (by
    change κ (tameProjection p h _) = 1
    rw [tameProjection_wildOne, map_one])⟩
  refine ⟨c, x₀, x₁, rfl, rfl, ?_, ?_⟩
  · intro t
    constructor
    · change
        (F (tameSection p h t * generator p h .wildZero * (tameSection p h t)⁻¹)).left.toAdd 1 = 0
      rw [map_mul, map_mul, map_inv, hF]
      change (F (tameSection p h t) * 1 * (F (tameSection p h t))⁻¹).left.toAdd 1 = 0
      rw [mul_one, mul_inv_cancel]
      rfl
    · change
        (F (tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹)).left.toAdd 1 =
          a (κ t)
      rw [map_mul, map_mul, map_inv, hF, hSection_apply]
      change ((inr (κ t)) * inl (Multiplicative.ofAdd a) * (inr (κ t))⁻¹).left.toAdd 1 = a (κ t)
      rw [← map_inv, ← SemidirectProduct.inl_aut]
      change a (1 * κ t) = a (κ t)
      rw [one_mul]
  · rintro z ⟨t, ht⟩
    change (F z.val).left.toAdd 1 = 0
    rw [ht, hSection_apply]
    rfl

end JannsenWingberg.Model
