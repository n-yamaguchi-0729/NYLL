/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.TameCupMarkedFaces

public import Nyll.JannsenWingberg.Cohomology.CupFromTrace
public import Nyll.JannsenWingberg.Cohomology.RelativeFreeRelatorTrace
public import Nyll.JannsenWingberg.Cohomology.TameCupFaces
public import Nyll.JannsenWingberg.Cohomology.ModelH2Trace
public import Mathlib.Data.Fintype.OfMap

/-! # The nonzero tame cup on a compatible finite stage -/

public section

noncomputable section

open scoped BigOperators

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.Presentations ProCGroups.WreathProducts

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime]

local notation "R[" p "]" => ZMod (p ^ 1)
local notation "W[" half ", " Δ ", " T "]" => PermutationalWreathProduct (Heisenberg half) Δ T

private theorem relativeTameProjection_section (h : ℤ_[p]ˣ)
    (t : TamePresentation.Carrier p) :
    tameProjection p h (fromRelativeFree p h (relativeTameSection p t)) = t := by
  let j := ((tameProjection p h).comp (fromRelativeFree p h)).comp (relativeTameSection p)
  have hj : j = _root_.ContinuousMonoidHom.id _ := by
    apply TamePresentation.hom_ext
    · change tameProjection p h (fromRelativeFree p h
        (relativeTameSection p (TamePresentation.sigma p))) = _
      rw [relativeTameSection_sigma]
      exact tameProjection_frobenius p h
    · change tameProjection p h (fromRelativeFree p h
        (relativeTameSection p (TamePresentation.tau p))) = _
      rw [relativeTameSection_tau]
      exact tameProjection_inertia p h
  exact DFunLike.congr_fun hj t

/-- The two scalar characters on the actual marked open model subgroup have nonzero cup
and the specified evaluations on its unramified, cyclotomic, and regular generators.
The compatible degree refinement computes the unramified carry. -/
theorem exists_nonzero_marked_tame_cup_of_degree_refinement
    (hp : 2 < p) (h : ℤ_[p]ˣ)
    {T Δ I : Type*} [Group T] [Finite T] [TopologicalSpace T] [DiscreteTopology T]
    [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [MulAction T Δ] [Fintype I]
    {f : ℕ} [NeZero (f * p ^ 1)] (hf : 0 < f) (v : Δ ≃ I × Fin f)
    (hI : ¬ p ∣ Fintype.card I)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →ₜ* Δ) (hκ : Function.Surjective (κ.comp q))
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (d : T →* Multiplicative (ZMod (f * p ^ 1)))
    (hi : ∀ t z, (v (t⁻¹ • z)).2 = unramifiedShift f (p ^ 1) (d t).toAdd (v z).2)
    (hds : d (q (TamePresentation.sigma p)) = Multiplicative.ofAdd 1)
    (hdt : d (q (TamePresentation.tau p)) = 1)
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (q (TamePresentation.sigma p))) = 1)
    (hχτ : χ (κ (q (TamePresentation.tau p))) = h) (hh : h ^ (p - 1) = 1)
    {half : R[p]} (hhalf : half + half = 1)
    [TopologicalSpace W[half, Δ, T]] [DiscreteTopology W[half, Δ, T]] :
    let X := ((κ.comp q).comp (tameProjection p h)).toMonoidHom.ker
    ∃ a b : ContinuousH1ZMod (p := p) (G := X),
      continuousH1CupClassLifted a b ≠ 0 ∧
      (∀ u : X, u.val = tameSection p h (TamePresentation.sigma p ^ f) →
        a (Additive.ofMul u) = 1 ∧ b (Additive.ofMul u) = 0) ∧
      (∀ x₀ : X, x₀.val = generator p h .wildZero →
        a (Additive.ofMul x₀) = 0 ∧ b (Additive.ofMul x₀) = 1) ∧
      ∀ (t : TamePresentation.Carrier p) (x₁ : X),
        x₁.val = tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        a (Additive.ofMul x₁) = 0 ∧ b (Additive.ofMul x₁) = 0 := by
  subst h
  let : Fintype Δ := Fintype.ofFinite Δ
  let h := χ (κ (q (TamePresentation.tau p)))
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos 1).ne'⟩
  let : TopologicalSpace (Heisenberg half) := ⊥
  let : DiscreteTopology (Heisenberg half) := ⟨rfl⟩
  let ν := κ.comp q
  let π := fromRelativeFree p h
  let X := (ν.comp (tameProjection p h)).toMonoidHom.ker
  let U := (ν.comp ((tameProjection p h).comp π)).toMonoidHom.ker
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (ProCGroups.ContinuousMonoidHom.isClosed_ker (ν.comp (tameProjection p h))).isCompact
  let j : U →ₜ* X :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1)
      continuous_toFun := (π.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
  let c (z : Δ) : R[p] := -(unramifiedCarry f (p ^ 1) 1 (v z).2 * (χ₀ z : R[p]))
  obtain ⟨Φ, hSec, hproj, hZero, hOne, hcenter, _⟩ :=
    exists_relativeFreeLift_unramifiedCyclotomic_trace p hf v q κ.toMonoidHom hTranslate d hi
      hds hdt χ 1 hh hhalf hχσ
  have hcenter' :
      Φ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
        SemidirectProduct.inl
          (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (c z))) := by
    change Φ (ProPResidual.mk p wild {freeTameRelator p}
      (freeWildRelator p (χ (κ.toMonoidHom (q (TamePresentation.tau p)))))) = _
    rw [hcenter]
    simp only [c, mul_one, χ₀]
  obtain ⟨a, b, hfaces⟩ :=
    exists_tamePreimage_faceCharacters p h q κ.toMonoidHom hTranslate Φ hproj c hcenter'
  let θ := relativeTamePreimageEvaluation p h q κ.toMonoidHom hTranslate Φ hproj
  let r₀ : RelativeFree p := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
  have hr₀ : π r₀ = 1 := by
    apply MonoidHom.mem_ker.mp
    change r₀ ∈ (fromRelativeFree p h).toMonoidHom.ker
    rw [fromRelativeFree_ker]
    exact subset_closedNormalClosure _ (Set.mem_singleton _)
  let r : U := ⟨r₀, MonoidHom.mem_ker.mpr (by
    change ν (tameProjection p h (π r₀)) = 1
    rw [hr₀, map_one, map_one])⟩
  let s (z : Δ) := Classical.choose (hκ z)
  have hs : Function.RightInverse s ν := fun z => Classical.choose_spec (hκ z)
  let orbit (z : Δ) : U := MulAut.conjNormal (relativeTameSection p (s z)) r
  let kerOrbit (z : Δ) : j.toMonoidHom.ker :=
    ⟨orbit z, MonoidHom.mem_ker.mpr (Subtype.ext (by
      change π (relativeTameSection p (s z) * r₀ * (relativeTameSection p (s z))⁻¹) = 1
      rw [map_mul, map_mul, hr₀, mul_one, map_inv, mul_inv_cancel]))⟩
  have hc (z : Δ) : (θ (orbit z)).central = c z := by
    obtain ⟨x, hx, hxθ⟩ := relativeTamePreimageEvaluation_conj_relator p h q κ.toMonoidHom
      hTranslate Φ hproj c (relativeTameSection p (s z)) hcenter'
    have hx' : x = orbit z := Subtype.ext hx
    rw [hx'] at hxθ
    change θ (orbit z) = Heisenberg.centralInclusion (Multiplicative.ofAdd
      (c (ν (tameProjection p h (π (relativeTameSection p (s z))))))) at hxθ
    rw [relativeTameProjection_section, hs z] at hxθ
    exact congrArg Heisenberg.central hxθ
  have hw : modelCharacterTrace χ₀ c = -(Fintype.card I : R[p]) := by
    simpa only [c, mul_one] using
      modelCharacterTrace_neg_unramifiedCarry p hf v χ₀ (1 : R[p])
  let e := ZMod.ringEquivCongr (pow_one p)
  let : TopologicalSpace (Heisenberg (e half)) := ⊥
  let : DiscreteTopology (Heisenberg (e half)) := ⟨rfl⟩
  let m : Heisenberg half →ₜ* Heisenberg (e half) :=
    { toFun := fun x => ⟨e x.first, e x.second, e x.central⟩
      map_one' := by
        apply Heisenberg.ext <;> exact e.map_zero
      map_mul' := fun x y => by
        apply Heisenberg.ext
        · exact e.map_add _ _
        · exact e.map_add _ _
        · change e (x.central + y.central + half * (x.first * y.second - x.second * y.first)) =
            e x.central + e y.central + e half * (e x.first * e y.second - e x.second * e y.first)
          simp only [map_add, map_mul, map_sub]
      continuous_toFun := continuous_of_discreteTopology }
  let conv (x : X →ₜ* Multiplicative (R[p])) : ContinuousH1ZMod (p := p) (G := X) :=
    { toFun := fun g => e (x g.toMul).toAdd
      map_zero' := by
        change e (x 1).toAdd = 0
        rw [map_one]
        exact e.map_zero
      map_add' := fun g k => by
        change e (x (g.toMul * k.toMul)).toAdd = _
        simp only [map_mul, toAdd_mul, map_add]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun t : Multiplicative (R[p]) => e t.toAdd)).comp
          x.continuous_toFun }
  have hhalf' : e half + e half = 1 := by rw [← map_add, hhalf, map_one]
  let χR := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp χ
  have hχ : (Units.map e.toRingHom.toMonoidHom).comp χ₀ = χR := by
    apply MonoidHom.ext
    intro z
    apply Units.ext
    exact padic_toZModPow_one_congr p (χ z)
  have hmTrace :
      modelCharacterTrace χR (fun z => e (c z)) = e (modelCharacterTrace χ₀ c) := by
    rw [← hχ]
    change (∑ z : Δ, (↑(((Units.map e.toRingHom.toMonoidHom).comp χ₀) z)⁻¹ : ZMod p) *
      e (c z)) = e (∑ z : Δ, (↑(χ₀ z)⁻¹ : R[p]) * c z)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro z _
    change _ = e.toRingHom _
    rw [map_mul]
    rfl
  have hMarked := tamePreimage_scalarFaces_marking p h hf q κ.toMonoidHom d
    (fun z => (v z).2) hi hds χ₀ Φ hSec (by simpa only [mul_one] using hZero) hOne a b hfaces
  refine ⟨conv a, conv b, continuousH1CupClassLifted_ne_zero_of_heisenbergTrace hhalf' j
    kerOrbit (modelCharacterTrace χR) ?_ (conv a) (conv b) (m.comp θ) ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro ζ
    exact cofinal_relator_restriction_trace_eq_zero p h hp ν s hs χ hχσ rfl hh ζ r rfl
  · intro x
    exact congrArg e (hfaces x).1.symm
  · intro x
    exact congrArg e (hfaces x).2.symm
  · change modelCharacterTrace χR (fun z => e (θ (orbit z)).central) ≠ 0
    simp only [hc]
    rw [hmTrace, hw, map_neg, map_natCast]
    exact neg_ne_zero.mpr (fun hz => hI ((CharP.cast_eq_zero_iff (ZMod p) p _).mp hz))
  · intro u hu
    obtain ⟨ha, hb⟩ := hMarked.1 u hu
    change e (a u).toAdd = 1 ∧ e (b u).toAdd = 0
    rw [ha, hb, map_one, map_zero]
    exact ⟨rfl, rfl⟩
  · intro x₀ hx
    obtain ⟨ha, hb⟩ := hMarked.2.1 x₀ hx
    change e (a x₀).toAdd = 0 ∧ e (b x₀).toAdd = 1
    rw [ha, hb, map_zero, map_one]
    exact ⟨rfl, rfl⟩
  · intro t x₁ hx
    obtain ⟨ha, hb⟩ := hMarked.2.2 t x₁ hx
    change e (a x₁).toAdd = 0 ∧ e (b x₁).toAdd = 0
    rw [ha, hb, map_zero]
    exact ⟨rfl, rfl⟩

/-- The actual marked open model subgroup has a nonzero continuous cup whenever its tame
projection has a compatible finite unramified degree refinement with prime-to-`p` inertia. -/
theorem exists_nonzero_tame_cup_of_degree_refinement
    (hp : 2 < p) (h : ℤ_[p]ˣ)
    {T Δ I : Type*} [Group T] [Finite T] [TopologicalSpace T] [DiscreteTopology T]
    [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [MulAction T Δ] [Fintype I]
    {f : ℕ} [NeZero (f * p ^ 1)] (hf : 0 < f) (v : Δ ≃ I × Fin f)
    (hI : ¬ p ∣ Fintype.card I)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →ₜ* Δ) (hκ : Function.Surjective (κ.comp q))
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (d : T →* Multiplicative (ZMod (f * p ^ 1)))
    (hi : ∀ t z, (v (t⁻¹ • z)).2 = unramifiedShift f (p ^ 1) (d t).toAdd (v z).2)
    (hds : d (q (TamePresentation.sigma p)) = Multiplicative.ofAdd 1)
    (hdt : d (q (TamePresentation.tau p)) = 1)
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (q (TamePresentation.sigma p))) = 1)
    (hχτ : χ (κ (q (TamePresentation.tau p))) = h) (hh : h ^ (p - 1) = 1)
    {half : R[p]} (hhalf : half + half = 1)
    [TopologicalSpace W[half, Δ, T]] [DiscreteTopology W[half, Δ, T]] :
    let X := ((κ.comp q).comp (tameProjection p h)).toMonoidHom.ker
    ∃ a b : ContinuousH1ZMod (p := p) (G := X), continuousH1CupClassLifted a b ≠ 0 := by
  obtain ⟨a, b, hCup, _, _, _⟩ :=
    exists_nonzero_marked_tame_cup_of_degree_refinement p hp h hf v hI q κ hκ hTranslate d hi
      hds hdt χ hχσ hχτ hh hhalf
  exact ⟨a, b, hCup⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)
open ClassFieldTower.ProP.FreeProPH2Cocycle

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "Tame" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => Tame ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)

/-- A finite degree refinement constructs the actual integral scalar cup of the
full model. Its faithful trace is the original weighted-relator trace, and the
computed cup coefficient is the negative inertia degree times the original
Frobenius unit. Both scalar characters retain every original marked evaluation. -/
theorem exists_integral_marked_tame_cup_of_degree_refinement
    (hp : 2 < p)
    (reps : Δ → Tame) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑(χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹ : R) ^ j)
    {T I : Type*} [Group T] [Finite T] [TopologicalSpace T] [DiscreteTopology T]
    [MulAction T Δ] [Fintype I] {m : ℕ} [NeZero (m * p ^ depth)]
    (hm : 0 < m) (v : Δ ≃ I × Fin m) (hI : ¬ p ∣ Fintype.card I)
    (q : Tame →ₜ* T) (κ : T →ₜ* Δ) (hκ : κ.comp q = quotientProj J)
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (d : T →* Multiplicative (ZMod (m * p ^ depth)))
    (hi : ∀ t z, (v (t⁻¹ • z)).2 =
      unramifiedShift m (p ^ depth) (d t).toAdd (v z).2)
    (hds : d (q (TamePresentation.sigma (p ^ f))) = Multiplicative.ofAdd 1)
    (hdt : d (q (TamePresentation.tau (p ^ f))) = 1) :
    let π := tameProjection p f n depth g β a b hf
    let X := (markedPreimage π J).toSubgroup
    ∃ (ν η : ContinuousH1ZMod (p := p ^ depth) (G := X))
      (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R),
      Function.Injective tr ∧
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) ν η) =
        -(Fintype.card I : R) * PadicInt.toZModPow depth (g : ℤ_[p]) ∧
      IsUnit (tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) ν η)) ∧
      (∀ u : X, u.val = tameSection p f n depth g β a b
          (TamePresentation.sigma (p ^ f) ^ m) →
        ν (Additive.ofMul u) = 1 ∧ η (Additive.ofMul u) = 0) ∧
      (∀ x₀ : X, x₀.val = generator p f n depth g β a b (.inr 0) →
        ν (Additive.ofMul x₀) = 0 ∧ η (Additive.ofMul x₀) = 1) ∧
      ∀ (i : Fin n) (t : Tame) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr i.succ) *
            (tameSection p f n depth g β a b t)⁻¹ →
        ν (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = 0 := by
  classical
  intro π X
  let : Fintype Δ := Fintype.ofEquiv (I × Fin m) v.symm
  let : NeZero (p ^ depth) := ⟨(pow_pos (Fact.out : p.Prime).pos depth).ne'⟩
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  let qF := fromRelativeFree p f n depth g β a b
  let πF := π.comp qF
  let U := (markedPreimage πF J).toSubgroup
  let jF : U →ₜ* X := markedRestriction (πE := πF) (πG := π) qF rfl J
  let half : R := (2 : R)⁻¹
  have hOdd : Odd (p ^ depth) :=
    ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)).pow
  have hhalf : half + half = 1 := by
    change (2 : R)⁻¹ + (2 : R)⁻¹ = 1
    rw [← two_mul]
    exact ZMod.coe_mul_inv_eq_one 2 hOdd.coprime_two_left
  let W := PermutationalWreathProduct (Heisenberg half) Δ T
  let : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  let : TopologicalSpace (Heisenberg half) := ⊥
  let : DiscreteTopology (Heisenberg half) := ⟨rfl⟩
  let profile (i : Fin (n + 1)) : Δ → Heisenberg half :=
    if i.val = 0 then (fun z => ⟨0, (χ z : R), 0⟩) else 1
  obtain ⟨Θ, hSec, hWild⟩ :=
    exists_relativeFreeLift_unramifiedCarry p f n depth q d (fun z => (v z).2) hi profile
  have hSecEval (t : Tame) : Θ (relativeTameSection p f n t) =
      unramifiedCarryWreathSection d (fun z => (v z).2) hi (q t) :=
    DFunLike.congr_fun hSec t
  have hZero : Θ (relativeGenerator p f n (.inr 0)) =
      SemidirectProduct.inl (fun z => ⟨0, (χ z : R), 0⟩) := by
    rw [hWild]
    rfl
  have hRegular (i : Fin n) : Θ (relativeGenerator p f n (.inr i.succ)) = 1 := by
    rw [hWild]
    change SemidirectProduct.inl
      (if i.val + 1 = 0 then (fun z => (⟨0, (χ z : R), 0⟩ : Heisenberg half)) else 1) = 1
    rw [ite_eq_right (Nat.succ_ne_zero _), map_one]
  have hFrom (i : Generator n) : qF (relativeGenerator p f n i) =
      generator p f n depth g β a b i := fromRelativeFree_mk p f n depth g β a b _
  have hFromSection (t : Tame) : qF (relativeTameSection p f n t) =
      tameSection p f n depth g β a b t := by
    have he : qF.comp (relativeTameSection p f n) = tameSection p f n depth g β a b := by
      apply TamePresentation.hom_ext
      · change qF (relativeTameSection p f n (TamePresentation.sigma (p ^ f))) = _
        rw [relativeTameSection_sigma, hFrom, tameSection_frobenius]
      · change qF (relativeTameSection p f n (TamePresentation.tau (p ^ f))) = _
        rw [relativeTameSection_tau, hFrom, tameSection_inertia]
    exact DFunLike.congr_fun he t
  let pr : W →ₜ* T := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hproj : ∀ z, (Θ z).right = q (π (qF z)) := by
    have he : pr.comp Θ = q.comp πF := by
      apply relativeHom_ext p f n
      intro i
      change (Θ (relativeGenerator p f n i)).right = q (π (qF (relativeGenerator p f n i)))
      rw [hFrom]
      cases i with
      | inl t =>
          cases t with
          | frobenius =>
              rw [← relativeTameSection_sigma, hSecEval, tameProjection_frobenius]
              rfl
          | inertia =>
              rw [← relativeTameSection_tau, hSecEval, tameProjection_inertia]
              rfl
      | inr i =>
          rw [hWild, tameProjection_wild, map_one]
          rfl
    exact DFunLike.congr_fun he
  have hComp (t : Tame) : κ (q t) = quotientProj J t := DFunLike.congr_fun hκ t
  let σ := q (TamePresentation.sigma (p ^ f))
  let τ := q (TamePresentation.tau (p ^ f))
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change q (TamePresentation.sigma (p ^ f)) * q (TamePresentation.tau (p ^ f)) *
      (q (TamePresentation.sigma (p ^ f)))⁻¹ = q (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hpe : ¬ p ∣ orderOf τ := by
    have hc := orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite τ) hTame
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff hf (orderOf τ) p).mp hc).symm
  have hχσ' : (χ (κ σ) : R) = PadicInt.toZModPow depth (g : ℤ_[p]) := by
    rw [hComp]
    exact hχσ
  have hχτ' : χ (κ τ) ^ (p - 1) = 1 := by
    rw [hComp]
    exact hχτ
  have hβ' : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) = (↑(χ (κ τ))⁻¹ : R) ^ j := by
    intro j
    rw [hComp]
    exact hβ j
  let r₀ := relativeWildRelator p f n depth g β a b
  let c (z : Δ) : R := -(unramifiedCarry m (p ^ depth) 1 (v z).2 *
    (PadicInt.toZModPow depth (g : ℤ_[p]) * (χ z : R)))
  have hσ : Θ (relativeGenerator p f n (.inl .frobenius)) =
      (⟨fun z => ⟨unramifiedCarry m (p ^ depth) 1 (v z).2, 0, 0⟩, σ⟩ : W) := by
    rw [← relativeTameSection_sigma, hSecEval]
    exact unramifiedCarryWreathSection_of_degree_one d _ hi σ hds
  have hτ : Θ (relativeGenerator p f n (.inl .inertia)) = SemidirectProduct.inr τ := by
    rw [← relativeTameSection_tau, hSecEval]
    exact unramifiedCarryWreathSection_of_degree_zero d _ hi τ hdt
  have hSeq : (fun i => Θ (wildSequence n (relativeGenerator p f n) i)) =
      fun i => if i = 0 then
        (SemidirectProduct.inl (fun z => ⟨0, (χ z : R), 0⟩) : W) else 1 := by
    funext i
    by_cases hi' : i < n + 1
    · rw [wildSequence_of_lt n _ i hi', hWild]
      change SemidirectProduct.inl
        (if i = 0 then (fun z => (⟨0, (χ z : R), 0⟩ : Heisenberg half)) else 1) = _
      split_ifs
      · rfl
      · exact map_one _
    · have hi0 : i ≠ 0 := by
        intro h
        subst i
        exact hi' (Nat.zero_lt_succ n)
      rw [wildSequence, dite_eq_right hi', map_one, ite_eq_right hi0]
  have hcenter : Θ r₀ = SemidirectProduct.inl
      (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (c z))) := by
    dsimp only [r₀]
    rw [relativeWildRelator_eq, map_wildRelator, hSeq, hσ, hτ]
    have hs (z : Δ) : (χ (z * κ σ) : R) =
        PadicInt.toZModPow depth (g : ℤ_[p]) * (χ z : R) := by
      rw [map_mul, Units.val_mul, hχσ', mul_comm]
    have ht (z : Δ) : (χ (z * κ τ) : R) = (χ (κ τ) : R) * (χ z : R) := by
      rw [map_mul, Units.val_mul, mul_comm]
    have heχ : χ (κ τ) ^ orderOf τ = 1 := by
      rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
    exact wildRelator_cyclotomic_axis p depth f n g β a b κ.toMonoidHom hTranslate
      σ τ (χ (κ τ)) (fun z => (χ z : R))
      (fun z => unramifiedCarry m (p ^ depth) 1 (v z).2) hβ'
      (orderOf τ) (orderOf_pos τ) hpe (pow_orderOf_eq_one τ) hχτ' heχ hhalf hs ht
  let K := (κ.toMonoidHom.comp (q.comp π).toMonoidHom).ker
  have suppliedFaces := exists_relatorQuotient_faceCharacters qF
    (fromRelativeFree_surjective p f n depth g β a b) r₀
    (fromRelativeFree_ker p f n depth g β a b) (q.comp π) κ.toMonoidHom
    hTranslate Θ hproj c hcenter
  obtain ⟨c₁, c₂, hfaces⟩ := suppliedFaces
  let inclusion : X →ₜ* K :=
    { toFun := fun z => ⟨z.1, MonoidHom.mem_ker.mpr (by
        change κ (q (π z.1)) = 1
        rw [hComp]
        exact quotientProj_eq_one_iff.mpr z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let ν := h1OfCharacter (c₁.comp inclusion)
  let η := h1OfCharacter (c₂.comp inclusion)
  have hFaces (z : U) : ν (Additive.ofMul (jF z)) = ((Θ z.1).left 1).first ∧
      η (Additive.ofMul (jF z)) = ((Θ z.1).left 1).second := by
    let u : K.comap qF.toMonoidHom := ⟨z.1, MonoidHom.mem_ker.mpr (by
      change κ (q (π (qF z.1))) = 1
      rw [hComp]
      exact quotientProj_eq_one_iff.mpr z.2)⟩
    exact hfaces u
  let θ : U →ₜ* Heisenberg half :=
    { toFun := fun z => (Θ z.1).left 1
      map_one' := by
        change (Θ 1).left 1 = 1
        rw [map_one]
        rfl
      map_mul' z z' := by
        have hz : κ (Θ z.1).right = 1 := by
          rw [hproj, hComp]
          exact quotientProj_eq_one_iff.mpr z.2
        change (Θ (z.1 * z'.1)).left 1 = (Θ z.1).left 1 * (Θ z'.1).left 1
        rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hz, mul_one]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun z : W => z.left 1)).comp
          (Θ.continuous_toFun.comp continuous_subtype_val) }
  obtain ⟨tr, htr, hTrace⟩ :=
    exists_injective_modelH2_primePower_trace_on_tamePreimage p hp f n depth depth hf
      le_rfl g β a b J reps hReps χ hχσ hχτ hβ
  obtain ⟨l, hl, hKernel⟩ := exists_cupCocycleLift_of_heisenbergLift hhalf jF ν η θ
    (fun z => (hFaces z).1.symm) (fun z => (hFaces z).2.symm)
  let zCup := continuousH1CupHomogeneousTwoCocycleLifted ν η
  have hConjCentral (t : Tame) :
      ((Θ (relativeTameSection p f n t * r₀ * (relativeTameSection p f n t)⁻¹)).left 1).central =
        c (quotientProj J t) := by
    rw [map_mul, map_mul, map_inv, hcenter, wreath_conj_central]
    change c ((Θ (relativeTameSection p f n t)).right⁻¹ • (1 : Δ)) = _
    rw [hSecEval]
    change c ((q t)⁻¹ • (1 : Δ)) = _
    rw [hTranslate, one_mul, hComp]
  have hProfile : relatorKernelEvaluation p f n depth hf g β a b J (p ^ depth) reps
      (invariantKernelCharacterOfLift jF zCup l hl) = c := by
    funext δ
    rw [relatorKernelEvaluation_apply]
    let N := closedNormalClosure ({r₀} : Set (RelativeFree p f n))
    let rN : N := ⟨r₀, subset_closedNormalClosure _ (Set.mem_singleton _)⟩
    let u := relatorKernelEquiv p f n depth hf g β a b J
      (MulAut.conjNormal (relativeTameSection p f n (reps δ)) rN)
    change (l u.1).left.down = c δ
    rw [hKernel _ (MonoidHom.mem_ker.mp u.2)]
    change ((Θ (relativeTameSection p f n (reps δ) * r₀ *
      (relativeTameSection p f n (reps δ))⁻¹)).left 1).central = _
    rw [hConjCentral, hReps δ]
  have hCup : tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) ν η) =
      -(Fintype.card I : R) * PadicInt.toZModPow depth (g : ℤ_[p]) := by
    have hTraceCup := hTrace zCup l hl
    have hTraceProfile := hTraceCup.trans (congrArg (modelCharacterTrace χ) hProfile)
    refine hTraceProfile.trans ?_
    have hC (δ : Δ) : c δ = -(unramifiedCarry m (p ^ depth) 1 (v δ).2 *
        ((χ δ : R) * PadicInt.toZModPow depth (g : ℤ_[p]))) := by
      dsimp only [c]
      ring
    rw [funext hC]
    exact modelCharacterTrace_neg_unramifiedCarry_integral (p ^ depth) hm v χ _
  have hEval (x : X) (y : RelativeFree p f n) (hy : qF y = x.val) :
      ν (Additive.ofMul x) = ((Θ y).left 1).first ∧
        η (Additive.ofMul x) = ((Θ y).left 1).second := by
    let u : U := ⟨y, by
      change π (qF y) ∈ J.toSubgroup
      rw [hy]
      exact x.2⟩
    have hu : jF u = x := Subtype.ext hy
    have he := hFaces u
    rwa [hu] at he
  refine ⟨ν, η, tr, htr, hCup, ?_, ?_, ?_, ?_⟩
  · rw [hCup]
    exact isUnit_unramified_cyclotomic_relatorTrace p depth g (Fintype.card I) hI
  · intro u hu
    let t := TamePresentation.sigma (p ^ f) ^ m
    have hl : qF (relativeTameSection p f n t) = u.val := (hFromSection t).trans hu.symm
    have he := hEval u (relativeTameSection p f n t) hl
    rw [hSecEval] at he
    have hDegree : (d (q t)).toAdd = (m : ZMod (m * p ^ depth)) := by
      change (d (q (TamePresentation.sigma (p ^ f) ^ m))).toAdd = _
      rw [map_pow, map_pow, hds, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    change ν (Additive.ofMul u) = unramifiedCarry m (p ^ depth) (d (q t)).toAdd (v 1).2 ∧
      η (Additive.ofMul u) = 0 at he
    have hCarry : unramifiedCarry m (p ^ depth) (m : ZMod (m * p ^ depth)) (v 1).2 = 1 := by
      simpa only [Nat.mul_one, Nat.cast_one] using
        Model.unramifiedCarry_natCast_mul (p ^ depth) m 1 (v 1).2
    rwa [hDegree, hCarry] at he
  · intro x hx
    have he := hEval x (relativeGenerator p f n (.inr 0)) ((hFrom _).trans hx.symm)
    rw [hZero] at he
    change ν (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = (χ 1 : R) at he
    rwa [map_one χ, Units.val_one] at he
  · intro i t x hx
    let y := relativeTameSection p f n t
    have hy : qF (y * relativeGenerator p f n (.inr i.succ) * y⁻¹) = x.val := by
      rw [map_mul, map_mul, map_inv, hFromSection, hFrom, hx]
    have he := hEval x (y * relativeGenerator p f n (.inr i.succ) * y⁻¹) hy
    rw [map_mul, map_mul, hRegular, mul_one, map_inv, mul_inv_cancel] at he
    exact he

end JannsenWingberg.FiniteExtensionModel
