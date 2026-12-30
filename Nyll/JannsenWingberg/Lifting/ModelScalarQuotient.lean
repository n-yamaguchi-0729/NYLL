/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame

/-! # Scalar exponent-two quotients of the actual model presentation -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

variable (p : ℕ) [Fact p.Prime]

local notation "R₂" => ZMod (p ^ 2)

variable {B S : Type*} [AddCommGroup B] [Module (ZMod (p ^ 2)) B] [Finite B]
  [Group S] [Finite S] [TopologicalSpace S] [DiscreteTopology S]

local notation "G[" ρ "]" => Multiplicative B ⋊[multiplicativeLinearAction ρ] S

/-- An exponent-two scalar assignment and an exponent-one regular assignment
satisfy the actual model relation in the indicated finite semidirect product. -/
theorem exists_scalarQuotientHom (hp : 2 < p) (h : ℤ_[p]ˣ)
    (κ : TamePresentation.Carrier p →ₜ* S) (ρ : S →* B ≃ₗ[R₂] B)
    (b₀ b₁ : B) (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e)
    (heτ : κ (TamePresentation.tau p) ^ e = 1) (heχ : h ^ e = 1)
    (hm : h ^ (p - 1) = 1)
    (hσ : ρ (κ (TamePresentation.sigma p)) b₀ = b₀)
    (hτ : ρ (κ (TamePresentation.tau p)) b₀ = PadicInt.toZModPow 2 (h : ℤ_[p]) • b₀)
    (h₁ : p • b₁ = 0) :
    let E := G[ρ]
    letI : TopologicalSpace E := ⊥
    ∃ Φ : Carrier p h →ₜ* E,
      (∀ t : TamePresentation.Carrier p, Φ (tameSection p h t) = SemidirectProduct.inr (κ t)) ∧
      Φ (generator p h .wildZero) = SemidirectProduct.inl (Multiplicative.ofAdd b₀) ∧
      Φ (generator p h .wildOne) = SemidirectProduct.inl (Multiplicative.ofAdd b₁) ∧
      ∀ x : Carrier p h, (Φ x).right = κ (tameProjection p h x) := by
  let E := G[ρ]
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (Multiplicative B × S) SemidirectProduct.equivProd.symm
  let inr : S →* E := SemidirectProduct.inr
  let inl : Multiplicative B →* E := SemidirectProduct.inl
  let pr : E →ₜ* S := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let σ := κ (TamePresentation.sigma p)
  let τ := κ (TamePresentation.tau p)
  let x₀ := inl (Multiplicative.ofAdd b₀)
  let x₁ := inl (Multiplicative.ofAdd b₁)
  have ht : σ * τ * σ⁻¹ = τ ^ p := by
    change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hs₀ : inr σ * x₀ * (inr σ)⁻¹ = x₀ := by
    change inr σ * inl (Multiplicative.ofAdd b₀) * (inr σ)⁻¹ = inl (Multiplicative.ofAdd b₀)
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    exact congrArg (fun b => inl (Multiplicative.ofAdd b)) hσ
  have hangle : angleWord p h x₀ (inr τ) = x₀ := by
    rw [angleWord_eq_weightedInertiaAverage p 2 ρ h τ b₀ e he hpe heτ hm heχ]
    apply congrArg (fun b => inl (Multiplicative.ofAdd b))
    apply weightedInertiaAverage_eq_self
      (h := PadicInt.toZModPow 2 (h : ℤ_[p]))
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [← map_natCast (PadicInt.toZModPow 2), ← map_mul]
      let u := (isUnit_padic_natCast p e hpe).unit
      have hu : (u : ℤ_[p]) = (e : ℤ_[p]) := (isUnit_padic_natCast p e hpe).unit_spec
      have hi : (↑u⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
        (congrArg ((↑u⁻¹ : ℤ_[p]) * ·) hu.symm).trans (Units.inv_mul u)
      exact (congrArg (PadicInt.toZModPow 2) hi).trans (map_one _)
    · exact hτ
  have hx₁ : x₁ ^ p = 1 := by
    change (inl (Multiplicative.ofAdd b₁)) ^ p = 1
    rw [← map_pow, ← ofAdd_nsmul, h₁, ofAdd_zero, map_one]
  let y := wildAuxiliary p h (inr σ) (inr τ) x₁
  have hy : y = inl y.left := by
    have hLeft : y.left = (inl y.left).left := rfl
    apply SemidirectProduct.ext hLeft
    change pr (wildAuxiliary p h (inr σ) (inr τ) x₁) = 1
    rw [map_wildAuxiliary]
    exact wildAuxiliary_one_of_tame_relation p hp h σ τ ht
  have hxy : Commute x₁ y := by
    rw [hy]
    exact (Commute.all (Multiplicative.ofAdd b₁) y.left).map inl
  have hcomm : x₁ * y * x₁⁻¹ * y⁻¹ = 1 := by
    rw [hxy.eq, mul_assoc y x₁ x₁⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  let g : Generator → E
    | .frobenius => inr σ
    | .inertia => inr τ
    | .wildZero => x₀
    | .wildOne => x₁
  have hTame : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    apply (TamePresentation.relator_eq_one_iff p _ _).2
    change inr σ * inr τ * (inr σ)⁻¹ = inr τ ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, ht]
  have hRel : wildRelator p h (g .frobenius) (g .inertia) (g .wildZero) (g .wildOne) = 1 := by
    change (inr σ * x₀ * (inr σ)⁻¹)⁻¹ * (angleWord p h x₀ (inr τ) * x₁ ^ p *
      (x₁ * y * x₁⁻¹ * y⁻¹)) = 1
    rw [hs₀, hangle, hx₁, hcomm, mul_one, mul_one, inv_mul_cancel]
  let N := closedNormalClosure (insert (g .wildZero) (Set.singleton (g .wildOne)))
  have hN : N ≤ pr.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal pr.isClosed_ker
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
  have hP : IsPGroup p N := by
    intro z
    refine ⟨2, Subtype.ext ?_⟩
    change z.val ^ (p ^ 2) = 1
    have hz : z.val = inl z.val.left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp (hN z.property))
    rw [hz, ← map_pow]
    change inl (Multiplicative.ofAdd ((p ^ 2) • z.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R₂, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    exact ⟨inferInstance, hP.to_quotient (U : Subgroup N)⟩
  let F := lift p h g hTame hRel hw
  have hF (i : Generator) : F (generator p h i) = g i := lift_generator p h g hTame hRel hw i
  let ι : S →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (tameSection p h) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (tameSection p h (TamePresentation.sigma p)) = inr σ
      rw [tameSection_frobenius, hF]
    · change F (tameSection p h (TamePresentation.tau p)) = inr τ
      rw [tameSection_inertia, hF]
  have hProj : pr.comp F = κ.comp (tameProjection p h) := by
    apply hom_ext p h
    intro i
    change pr (F (generator p h i)) = κ (tameProjection p h (generator p h i))
    rw [hF]
    cases i
    · exact congrArg κ (tameProjection_frobenius p h).symm
    · exact congrArg κ (tameProjection_inertia p h).symm
    · rw [tameProjection_wildZero, map_one]
      rfl
    · rw [tameProjection_wildOne, map_one]
      rfl
  exact ⟨F, DFunLike.congr_fun hSection, hF .wildZero, hF .wildOne, DFunLike.congr_fun hProj⟩

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

/-- The complete presentation maps to an abelian wild target of any coefficient depth.
The cyclotomic scalar, all regular generators, and the original tame section are retained.
The exact normalized relator is evaluated before the map is factored through the model. -/
theorem exists_scalarQuotientHom
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {B S : Type*} [AddCommGroup B] [Module (ZMod (p ^ k)) B] [Finite B]
    [Group S] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* S)
    (ρ : S →* B ≃ₗ[ZMod (p ^ k)] B) (χ : S →* (ZMod (p ^ k))ˣ)
    (z : Fin (n + 1) → B)
    (hσ : ρ (κ (TamePresentation.sigma (p ^ f))) (z 0) =
      PadicInt.toZModPow k (g : ℤ_[p]) • z 0)
    (hτ : ρ (κ (TamePresentation.tau (p ^ f))) (z 0) =
      (χ (κ (TamePresentation.tau (p ^ f))) : ZMod (p ^ k)) • z 0)
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j)
    (hRegular : ∀ i : Fin n, (p ^ depth) • z i.succ = 0) :
    let E := Multiplicative B ⋊[multiplicativeLinearAction ρ] S
    letI : TopologicalSpace E := ⊥
    ∃ Φ : Carrier p f n depth g β a b →ₜ* E,
      (∀ t, Φ (tameSection p f n depth g β a b t) = SemidirectProduct.inr (κ t)) ∧
      (∀ i, Φ (generator p f n depth g β a b (.inr i)) =
        SemidirectProduct.inl (Multiplicative.ofAdd (z i))) ∧
      ∀ x, (Φ x).right = κ (tameProjection p f n depth g β a b hf x) := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ k)
  let E := Multiplicative B ⋊[multiplicativeLinearAction ρ] S
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (Multiplicative B × S) SemidirectProduct.equivProd.symm
  let σ := κ (TamePresentation.sigma (p ^ f))
  let τ := κ (TamePresentation.tau (p ^ f))
  let inr : S →* E := SemidirectProduct.inr
  let inl : Multiplicative B →* E := SemidirectProduct.inl
  let πE : E →ₜ* S := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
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
  let invE : R := PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p])
  have hE : invE * (orderOf τ : R) = 1 := by
    have hu : (↑eu.unit⁻¹ : ℤ_[p]) * (orderOf τ : ℤ_[p]) = 1 :=
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans (Units.inv_mul eu.unit)
    change PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p]) *
      (orderOf τ : ZMod (p ^ k)) = 1
    rw [← map_natCast (PadicInt.toZModPow k), ← map_mul, hu, map_one]
  have hNorm : weightedInertiaAverage ρ cτ τ (orderOf τ) invE (z 0) = z 0 :=
    weightedInertiaAverage_eq_self ρ cτ (χ τ : R) τ (orderOf τ) invE (z 0)
      (Units.inv_mul (χ τ)) hE hτ
  have hZero : zN 0 = z 0 := dite_eq_left (Nat.zero_lt_succ n)
  have hOne : (p ^ depth) • zN 1 = 0 := by
    dsimp only [zN]
    split_ifs with hi
    · let i : Fin n := ⟨0, by omega⟩
      exact hRegular i
    · exact nsmul_zero _
  have hSeq : wildSequence n w = fun i => inl (Multiplicative.ofAdd (zN i)) := by
    funext i
    unfold wildSequence zN
    split_ifs
    · rfl
    · exact (map_one inl).symm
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
    rw [hZero, hNorm, hσ, sub_self, hOne, zero_add, ofAdd_zero, map_one]
  let N := closedNormalClosure (Set.range (fun i : Fin (n + 1) => w (.inr i)))
  have hN : N ≤ πE.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal
    · exact πE.isClosed_ker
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
  have hMark : πE.comp F = κ.comp (tameProjection p f n depth g β a b hf) := by
    apply hom_ext p f n depth g β a b
    intro i
    change πE (F (generator p f n depth g β a b i)) =
      κ (tameProjection p f n depth g β a b hf (generator p f n depth g β a b i))
    rw [hF]
    cases i with
    | inl t =>
        cases t with
        | frobenius => exact congrArg κ (tameProjection_frobenius p f n depth g β a b hf).symm
        | inertia => exact congrArg κ (tameProjection_inertia p f n depth g β a b hf).symm
    | inr i => rw [tameProjection_wild, map_one]; rfl
  let ι : S →ₜ* E := ⟨inr, continuous_of_discreteTopology⟩
  have hSection : F.comp (tameSection p f n depth g β a b) = ι.comp κ := by
    apply TamePresentation.hom_ext
    · change F (tameSection p f n depth g β a b (TamePresentation.sigma (p ^ f))) = inr σ
      rw [tameSection_frobenius, hF]
    · change F (tameSection p f n depth g β a b (TamePresentation.tau (p ^ f))) = inr τ
      rw [tameSection_inertia, hF]
  exact ⟨F, DFunLike.congr_fun hSection, fun i => hF (.inr i), DFunLike.congr_fun hMark⟩

end JannsenWingberg.FiniteExtensionModel
