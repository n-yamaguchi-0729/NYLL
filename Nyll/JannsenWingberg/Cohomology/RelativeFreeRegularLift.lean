/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Presentation.RelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
import Nyll.JannsenWingberg.Cohomology.ModelCohomology
import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame

/-! # Prime-power regular character lifts on the relative free tame preimage -/

public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The regular coordinate lifts to prime-power coefficients on the relative free subgroup.
The wild relation takes the value `p` times the prescribed coordinate along each tame conjugate. -/
theorem exists_cofinal_regular_coefficientLift (hp : 2 < p) (s : ℕ)
    (κ : TamePresentation.Carrier p →ₜ* Δ) (a : Δ → ZMod (p ^ s)) :
    let U := (κ.comp ((tameProjection p h).comp (fromRelativeFree p h))).toMonoidHom.ker
    let r := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
    ∃ c : Additive U →ₜ+ ZMod (p ^ s),
      (∀ (t : TamePresentation.Carrier p) (x : U), (x : RelativeFree p) =
        relativeTameSection p t → c (Additive.ofMul x) = 0) ∧
      (∀ (t : TamePresentation.Carrier p) (x : U), (x : RelativeFree p) =
        relativeTameSection p t * relativeGenerator p .wildZero * (relativeTameSection p t)⁻¹ →
        c (Additive.ofMul x) = 0) ∧
      (∀ (t : TamePresentation.Carrier p) (x : U), (x : RelativeFree p) =
        relativeTameSection p t * relativeGenerator p .wildOne * (relativeTameSection p t)⁻¹ →
        c (Additive.ofMul x) = a (κ t)) ∧
      ∀ (t : TamePresentation.Carrier p) (x : U), (x : RelativeFree p) =
        relativeTameSection p t * r * (relativeTameSection p t)⁻¹ →
        c (Additive.ofMul x) = (p : ZMod (p ^ s)) * a (κ t) := by
  intro U r
  let R := ZMod (p ^ s)
  let B := Δ → R
  let A := Multiplicative B
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := A ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (A × Δ) SemidirectProduct.equivProd.symm
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : A →* E := SemidirectProduct.inl
  let pr : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let t₀ : TamePresentation.Carrier p →ₜ* E :=
    ⟨inr.comp κ.toMonoidHom, (continuous_of_discreteTopology (f := inr)).comp κ.continuous_toFun⟩
  let x₁ := inl (Multiplicative.ofAdd a)
  let g : Generator → E
    | .frobenius => t₀ (TamePresentation.sigma p)
    | .inertia => t₀ (TamePresentation.tau p)
    | .wildZero => 1
    | .wildOne => x₁
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    change TamePresentation.relator p (t₀.toMonoidHom (TamePresentation.sigma p))
      (t₀.toMonoidHom (TamePresentation.tau p)) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff p _ _).mpr (TamePresentation.relation p), map_one]
  let N := closedNormalClosure {g .wildZero, g .wildOne}
  have hN : N ≤ pr.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal pr.isClosed_ker
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact MonoidHom.mem_ker.mpr (map_one pr)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
  have hP : IsPGroup p N := by
    intro z
    refine ⟨s, Subtype.ext ?_⟩
    change z.val ^ (p ^ s) = 1
    have hz : z.val = inl z.val.left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp (hN z.property))
    rw [hz, ← map_pow]
    change inl (Multiplicative.ofAdd ((p ^ s) • z.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro V
    exact ⟨inferInstance, hP.to_quotient (V : Subgroup N)⟩
  let F := relativeLift p g ht hw
  have hF (i : Generator) : F (relativeGenerator p i) = g i := relativeLift_generator p g ht hw i
  have hSec : F.comp (relativeTameSection p) = t₀ := by
    apply TamePresentation.hom_ext
    · change F (relativeTameSection p (TamePresentation.sigma p)) = g .frobenius
      rw [relativeTameSection_sigma, hF]
    · change F (relativeTameSection p (TamePresentation.tau p)) = g .inertia
      rw [relativeTameSection_tau, hF]
  have hSection (t : TamePresentation.Carrier p) :
      F (relativeTameSection p t) = inr (κ t) := DFunLike.congr_fun hSec t
  have hProj : pr.comp F = κ.comp ((tameProjection p h).comp (fromRelativeFree p h)) := by
    apply relativeHom_ext p
    intro i
    change pr (F (relativeGenerator p i)) =
      κ (tameProjection p h (fromRelativeFree p h (relativeGenerator p i)))
    rw [hF, show fromRelativeFree p h (relativeGenerator p i) = generator p h i from
      fromRelativeFree_mk p h _]
    cases i
    · rw [tameProjection_frobenius]
      rfl
    · rw [tameProjection_inertia]
      rfl
    · rw [tameProjection_wildZero]
      change pr 1 = κ 1
      rw [map_one, map_one]
    · rw [tameProjection_wildOne, map_one]
      exact SemidirectProduct.rightHom_inl _
  have hRight (z : U) : (F z.val).right = 1 := by
    change (pr.comp F) z.val = 1
    rw [hProj]
    exact MonoidHom.mem_ker.mp z.property
  let c : Additive U →ₜ+ R :=
    { toFun := fun z => (F z.toMul.val).left.toAdd 1
      map_zero' := by
        change (F 1).left.toAdd 1 = 0
        rw [map_one]
        rfl
      map_add' z w := by
        change (F (z.toMul.val * w.toMul.val)).left.toAdd 1 =
          (F z.toMul.val).left.toAdd 1 + (F w.toMul.val).left.toAdd 1
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply]
        rfl
      continuous_toFun := (continuous_of_discreteTopology (f := fun e : E => e.left.toAdd 1)).comp
        (F.continuous_toFun.comp continuous_subtypeVal) }
  have hRel : F r = inl (Multiplicative.ofAdd (p • a)) := by
    let σ := κ (TamePresentation.sigma p)
    let τ := κ (TamePresentation.tau p)
    let y := wildAuxiliary p h (inr σ) (inr τ) x₁
    have hTame : σ * τ * σ⁻¹ = τ ^ p := by
      change κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
        (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p
      rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
    have hYRight : y.right = 1 := by
      change pr (wildAuxiliary p h (inr σ) (inr τ) x₁) = 1
      rw [map_wildAuxiliary]
      exact wildAuxiliary_one_of_tame_relation p hp h σ τ hTame
    have hY : y = inl y.left := SemidirectProduct.ext rfl hYRight
    have hxy : x₁ * y = y * x₁ := by
      change inl (Multiplicative.ofAdd a) * y = y * inl (Multiplicative.ofAdd a)
      rw [hY, ← map_mul, ← map_mul, mul_comm (Multiplicative.ofAdd a)]
    have hcomm : x₁ * y * x₁⁻¹ * y⁻¹ = 1 := by
      rw [hxy, mul_assoc y x₁ x₁⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
    have hangle : angleWord p h 1 (inr τ) = 1 := by
      have hword := congrArg t₀ (wildRelator_tame p h)
      rw [wildRelator_one_one, map_angleWord, map_one] at hword
      exact hword
    have hWord : r = wildRelator p h (relativeGenerator p .frobenius)
        (relativeGenerator p .inertia) (relativeGenerator p .wildZero)
        (relativeGenerator p .wildOne) :=
      map_wildRelator p (ProPResidual.mk p wild {freeTameRelator p}) h _ _ _ _
    rw [hWord, map_wildRelator, hF, hF, hF, hF]
    change wildRelator p h (inr σ) (inr τ) 1 x₁ = _
    simp only [wildRelator, hangle, one_mul, mul_one, mul_inv_cancel, inv_one]
    change x₁ ^ p * (x₁ * y * x₁⁻¹ * y⁻¹) = _
    rw [hcomm, mul_one]
    change (inl (Multiplicative.ofAdd a)) ^ p = _
    rw [← map_pow, ← ofAdd_nsmul]
  have hEval (t : TamePresentation.Carrier p) (u : RelativeFree p) (b : B)
      (hu : F u = inl (Multiplicative.ofAdd b)) :
      (F (relativeTameSection p t * u * (relativeTameSection p t)⁻¹)).left.toAdd 1 = b (κ t) := by
    rw [map_mul, map_mul, map_inv, hSection, hu, ← map_inv, ← SemidirectProduct.inl_aut]
    change b (1 * κ t) = b (κ t)
    rw [one_mul]
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro t z hz
    change (F z.val).left.toAdd 1 = 0
    rw [hz, hSection]
    rfl
  · intro t z hz
    change (F z.val).left.toAdd 1 = 0
    rw [hz]
    exact hEval t _ 0 ((hF .wildZero).trans (map_one inl).symm)
  · intro t z hz
    change (F z.val).left.toAdd 1 = a (κ t)
    rw [hz]
    exact hEval t _ a (hF .wildOne)
  · intro t z hz
    change (F z.val).left.toAdd 1 = (p : R) * a (κ t)
    rw [hz, hEval t _ (p • a) hRel, Pi.smul_apply, nsmul_eq_mul]

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations ProCGroups.ProC

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- All regular profiles lift at any prime-power coefficient depth on the
original full relative-free preimage. The original relator takes precisely its
depth power times the first regular profile. No congruence on the original lift
function at this higher coefficient depth is required. -/
theorem exists_cofinal_regular_coefficientLift
    (hp : 2 < p) (hn : 0 < n) (k : ℕ)
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ)
    (A : Fin n → Δ → ZMod (p ^ k)) :
    let π := tameProjection p f n depth g β a b hf
    let φ := fromRelativeFree p f n depth g β a b
    let U := (κ.comp (π.comp φ)).toMonoidHom.ker
    let r := relativeWildRelator p f n depth g β a b
    ∃ c : Additive U →ₜ+ ZMod (p ^ k),
      (∀ (t : TamePresentation.Carrier (p ^ f)) (x : U), x.val =
        relativeTameSection p f n t → c (Additive.ofMul x) = 0) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (x : U), x.val =
        relativeTameSection p f n t * relativeGenerator p f n (.inr 0) *
          (relativeTameSection p f n t)⁻¹ → c (Additive.ofMul x) = 0) ∧
      (∀ (i : Fin n) (t : TamePresentation.Carrier (p ^ f)) (x : U), x.val =
        relativeTameSection p f n t * relativeGenerator p f n (.inr i.succ) *
          (relativeTameSection p f n t)⁻¹ → c (Additive.ofMul x) = A i (κ t)) ∧
      ∀ (t : TamePresentation.Carrier (p ^ f)) (x : U), x.val =
        relativeTameSection p f n t * r * (relativeTameSection p f n t)⁻¹ →
        c (Additive.ofMul x) = (p ^ depth : ZMod (p ^ k)) * A ⟨0, hn⟩ (κ t) := by
  intro π φ U r
  let R := ZMod (p ^ k)
  let B := Δ → R
  let L := Multiplicative B
  let : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  let ρ : Δ →* B ≃ₗ[R] B := characterRightTranslationAction
  let E := L ⋊[multiplicativeLinearAction ρ] Δ
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv (L × Δ) SemidirectProduct.equivProd.symm
  let inr : Δ →* E := SemidirectProduct.inr
  let inl : L →* E := SemidirectProduct.inl
  let pr : E →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let t₀ : TamePresentation.Carrier (p ^ f) →ₜ* E :=
    ⟨inr.comp κ.toMonoidHom, (continuous_of_discreteTopology (f := inr)).comp κ.continuous_toFun⟩
  let profile (i : Fin (n + 1)) : B := Fin.cases 0 A i
  let values : Generator n → E
    | .inl .frobenius => t₀ (TamePresentation.sigma (p ^ f))
    | .inl .inertia => t₀ (TamePresentation.tau (p ^ f))
    | .inr i => inl (Multiplicative.ofAdd (profile i))
  have ht : TamePresentation.relator (p ^ f) (values (.inl .frobenius))
      (values (.inl .inertia)) = 1 := by
    change TamePresentation.relator (p ^ f) (t₀.toMonoidHom (TamePresentation.sigma (p ^ f)))
      (t₀.toMonoidHom (TamePresentation.tau (p ^ f))) = 1
    rw [← TamePresentation.map_relator t₀.toMonoidHom,
      (TamePresentation.relator_eq_one_iff (p ^ f) _ _).mpr
        (TamePresentation.relation (p ^ f)), map_one]
  let N := closedNormalClosure (Set.range (fun i : Fin (n + 1) => values (.inr i)))
  have hN : N ≤ pr.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal pr.isClosed_ker
    rintro z ⟨i, rfl⟩
    exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
  have hP : IsPGroup p N := by
    intro z
    refine ⟨k, Subtype.ext ?_⟩
    change z.val ^ (p ^ k) = 1
    have hz : z.val = inl z.val.left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp (hN z.property))
    rw [hz, ← map_pow]
    change inl (Multiplicative.ofAdd ((p ^ k) • z.val.left.toAdd)) = 1
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul, ofAdd_zero, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) N := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro V
    exact ⟨inferInstance, hP.to_quotient (V : Subgroup N)⟩
  let F := relativeLift p f n values ht hw
  have hF (i : Generator n) : F (relativeGenerator p f n i) = values i :=
    relativeLift_generator p f n values ht hw i
  have hSec : F.comp (relativeTameSection p f n) = t₀ := by
    apply TamePresentation.hom_ext
    · change F (relativeTameSection p f n (TamePresentation.sigma (p ^ f))) =
        values (.inl .frobenius)
      rw [relativeTameSection_sigma, hF]
    · change F (relativeTameSection p f n (TamePresentation.tau (p ^ f))) =
        values (.inl .inertia)
      rw [relativeTameSection_tau, hF]
  have hSection (t : TamePresentation.Carrier (p ^ f)) :
      F (relativeTameSection p f n t) = inr (κ t) := DFunLike.congr_fun hSec t
  have hFrom (i : Generator n) : φ (relativeGenerator p f n i) =
      generator p f n depth g β a b i := fromRelativeFree_mk p f n depth g β a b _
  have hProj : pr.comp F = κ.comp (π.comp φ) := by
    apply relativeHom_ext p f n
    intro i
    change pr (F (relativeGenerator p f n i)) = κ (π (φ (relativeGenerator p f n i)))
    rw [hF, hFrom]
    cases i with
    | inl t =>
        cases t with
        | frobenius =>
            rw [tameProjection_frobenius]
            rfl
        | inertia =>
            rw [tameProjection_inertia]
            rfl
    | inr i =>
        rw [tameProjection_wild, map_one]
        exact SemidirectProduct.rightHom_inl _
  have hRight (z : U) : (F z.val).right = 1 := by
    change (pr.comp F) z.val = 1
    rw [hProj]
    exact MonoidHom.mem_ker.mp z.property
  let c : Additive U →ₜ+ R :=
    { toFun := fun z => (F z.toMul.val).left.toAdd 1
      map_zero' := by
        change (F 1).left.toAdd 1 = 0
        rw [map_one]
        rfl
      map_add' z w := by
        change (F (z.toMul.val * w.toMul.val)).left.toAdd 1 =
          (F z.toMul.val).left.toAdd 1 + (F w.toMul.val).left.toAdd 1
        rw [map_mul, SemidirectProduct.mul_left, hRight, map_one, MulAut.one_apply]
        rfl
      continuous_toFun := (continuous_of_discreteTopology (f := fun e : E => e.left.toAdd 1)).comp
        (F.continuous_toFun.comp continuous_subtypeVal) }
  let coeff (i : ℕ) : B := if hi : i < n + 1 then profile ⟨i, hi⟩ else 0
  have hCoeff₀ : coeff 0 = 0 := by
    dsimp only [coeff]
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hCoeff₁ : coeff 1 = A ⟨0, hn⟩ := by
    dsimp only [coeff]
    rw [dite_eq_left (Nat.succ_lt_succ hn)]
    rfl
  have hSeq : (fun i => F (wildSequence n (relativeGenerator p f n) i)) =
      fun i => inl (Multiplicative.ofAdd (coeff i)) := by
    funext i
    by_cases hi : i < n + 1
    · rw [wildSequence_of_lt n _ i hi, hF]
      simp only [coeff, dite_eq_left hi]
      rfl
    · rw [wildSequence, dite_eq_right hi, map_one]
      simp only [coeff, dite_eq_right hi, ofAdd_zero, map_one]
  have hRel : F r = inl (Multiplicative.ofAdd ((p ^ depth) • A ⟨0, hn⟩)) := by
    dsimp only [r]
    rw [relativeWildRelator_eq, map_wildRelator, hSeq, hF, hF]
    change wildRelator p f n depth g β a b
      (SemidirectProduct.inr (κ (TamePresentation.sigma (p ^ f))) : E)
      (SemidirectProduct.inr (κ (TamePresentation.tau (p ^ f))))
      (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (coeff i))) = _
    have hrel := wildRelator_eq_inl_power_of_scalar_zero p k ρ hp f n depth hf
      g β a b κ coeff hCoeff₀
    rw [hCoeff₁] at hrel
    exact hrel
  have hEval (t : TamePresentation.Carrier (p ^ f)) (z : RelativeFree p f n) (b₀ : B)
      (hz : F z = inl (Multiplicative.ofAdd b₀)) :
      (F (relativeTameSection p f n t * z * (relativeTameSection p f n t)⁻¹)).left.toAdd 1 =
        b₀ (κ t) := by
    rw [map_mul, map_mul, map_inv, hSection, hz, ← map_inv, ← SemidirectProduct.inl_aut]
    change b₀ (1 * κ t) = b₀ (κ t)
    rw [one_mul]
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro t z hz
    change (F z.val).left.toAdd 1 = 0
    rw [hz, hSection]
    rfl
  · intro t z hz
    change (F z.val).left.toAdd 1 = 0
    rw [hz]
    exact hEval t _ 0 (hF (.inr 0))
  · intro i t z hz
    change (F z.val).left.toAdd 1 = A i (κ t)
    rw [hz]
    exact hEval t _ (A i) (hF (.inr i.succ))
  · intro t z hz
    change (F z.val).left.toAdd 1 = (p ^ depth : R) * A ⟨0, hn⟩ (κ t)
    rw [hz, hEval t _ ((p ^ depth) • A ⟨0, hn⟩) hRel, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_pow]

end JannsenWingberg.FiniteExtensionModel
