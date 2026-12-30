/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularBockstein
public import Nyll.JannsenWingberg.Tame.TameFiniteStages
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
import Nyll.JannsenWingberg.Arithmetic.MarkedPlane
import Nyll.JannsenWingberg.Cohomology.ModelCharacterCount
import Nyll.JannsenWingberg.Cohomology.ModelCharacterExistence
import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicBockstein
import Nyll.JannsenWingberg.Cohomology.UnramifiedBockstein

/-! # Marked degree-one coordinates and the Bockstein trace on factorial model stages -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFormation
open ProCGroups ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p h
local notation "X" => markedPreimage π J
local notation "H" => ContinuousH1ZMod (p := p) (G := X)

local instance {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (q : E →ₜ* T) (J₀ : OpenNormalSubgroup T) : IsTopologicalGroup (markedPreimage q J₀) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage q J₀ : Subgroup E)))

private theorem exists_marked_neutral_unramified {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m) :
    letI : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
    ∃ (a : X) (ν : H),
      a.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m) ∧
      ν (Additive.ofMul a) = 1 ∧ (∀ x : X, π x.val = 1 → ν (Additive.ofMul x) = 0) ∧
      modPBockstein p ν = 0 := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
  let f := TamePresentation.frobeniusPeriod M m
  have hd : ∃ d : (J : Subgroup T) →ₜ* ZHatMul,
      ∃ a : (J : Subgroup T), a.val = TamePresentation.sigma p ^ f ∧
        d a = Multiplicative.ofAdd (1 : ZHat) := by
    rw [hJ]
    obtain ⟨d, _, a, ha, hda⟩ := TamePresentation.exists_stage_unramifiedDegree p hM m
    exact ⟨d, a, ha, hda⟩
  obtain ⟨d, a, ha, hda⟩ := hd
  let q : X →ₜ* (J : Subgroup T) :=
    ⟨((π).toMonoidHom.comp (X : Subgroup _).subtype).codRestrict J (fun x => x.property),
      ((π).continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  have hsec (t : T) : π (tameSection p h t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) t
  let x : X := ⟨tameSection p h a.val, by
    change π (tameSection p h a.val) ∈ (J : Subgroup T)
    rw [hsec]
    exact a.property⟩
  let d₀ : Additive X →ₜ+ ZHat :=
    ⟨(d.comp q).toMonoidHom.toAdditive, (d.comp q).continuous_toFun⟩
  let red := zHatReduction p (Fact.out : p.Prime).pos
  let ν := red.comp d₀
  refine ⟨x, ν, congrArg (tameSection p h) ha, ?_, ?_, modPBockstein_zHatReduction_eq_zero p d₀⟩
  · change red ((d (q x)).toAdd) = 1
    rw [show q x = a from Subtype.ext (hsec a.val), hda]
    exact zHatReduction_one _ _
  · intro y hy
    change red ((d (q y)).toAdd) = 0
    rw [show q y = 1 from Subtype.ext hy, map_one]
    exact map_zero red

private theorem exists_marked_neutral_cyclotomic (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (x₀ x₁ : X) (hx₀ : x₀.val = generator p h .wildZero)
    (hx₁ : x₁.val = generator p h .wildOne) :
    letI : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
    ∃ ζ : H,
      (∀ (t : T) (x : X), x.val = tameSection p h t → ζ (Additive.ofMul x) = 0) ∧
      ζ (Additive.ofMul x₀) = 1 ∧
      (∀ t : T, ζ (Additive.ofMul (MulAut.conjNormal (tameSection p h t) x₁)) = 0) ∧
      modPBockstein p ζ = 0 := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
  let κ := quotientProj J
  let K := (κ.comp π).toMonoidHom.ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (ProCGroups.ContinuousMonoidHom.isClosed_ker (κ.comp π)).isCompact
  let v : X →ₜ* K :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let v₀ : Additive X →ₜ+ Additive K := ⟨v.toMonoidHom.toAdditive, v.continuous_toFun⟩
  obtain ⟨a, u₀, u₁, hu₀, hu₁, ha₀, ha₁, heq, htame, hb⟩ :=
    exists_cofinal_cyclotomic_character_bockstein_eq_zero p h κ χ hχσ hχτ hh
  let ζ : H := a.comp v₀
  refine ⟨ζ, fun t y hy => htame t (v y) hy, ?_, ?_, ?_⟩
  · change a (Additive.ofMul (v x₀)) = 1
    rw [show v x₀ = u₀ from Subtype.ext (hx₀.trans hu₀.symm), ha₀]
  · intro t
    have hv : v (MulAut.conjNormal (tameSection p h t) x₁) =
        MulAut.conjNormal (tameSection p h t) u₁ := by
      have h₁ : v x₁ = u₁ := Subtype.ext (hx₁.trans hu₁.symm)
      rw [← h₁]
      rfl
    change a (Additive.ofMul (v (MulAut.conjNormal (tameSection p h t) x₁))) = 0
    rw [hv, heq, ha₁, mul_zero]
  · obtain ⟨l, hl⟩ := (exists_modPSquare_characterLift_iff_bockstein_eq_zero p a).mpr hb
    apply (exists_modPSquare_characterLift_iff_bockstein_eq_zero p ζ).mp
    exact ⟨l.comp v₀, fun x => hl (v₀ x)⟩

/-- Marked evaluations give all degree-one coordinates on a factorial model stage. The
ordinary Bockstein of every character has trace equal to the weighted regular profile. -/
theorem exists_factorial_characterCoordinates_and_bocksteinTrace (hp : 2 < p) [Fintype Δ]
    {M : ℕ} (hM : 0 < M) (m : ℕ) (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J)) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    letI : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
    ∃ (u x₀ x₁ : X) (e : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
      (tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p),
      u.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m) ∧
      x₀.val = generator p h .wildZero ∧ x₁.val = generator p h .wildOne ∧
      Function.Injective tr ∧
      (∀ c, e c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
        fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)))) ∧
      ∀ c, tr (modPBockstein p c) =
        modelCharacterTrace ((Units.map PadicInt.toZMod.toMonoidHom).comp χ) (e c).2.2 := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
  let x₀ : X := ⟨generator p h .wildZero, by
    change π (generator p h .wildZero) ∈ (J : Subgroup T)
    rw [tameProjection_wildZero]
    exact (J : Subgroup T).one_mem⟩
  let x₁ : X := ⟨generator p h .wildOne, by
    change π (generator p h .wildOne) ∈ (J : Subgroup T)
    rw [tameProjection_wildOne]
    exact (J : Subgroup T).one_mem⟩
  let y (δ : Δ) : X := MulAut.conjNormal (tameSection p h (s δ)) x₁
  obtain ⟨u, ν, hu, hνu, hνWild, hνB⟩ := exists_marked_neutral_unramified p h J hM m hJ
  obtain ⟨ζ, hζTame, hζ₀, hζ₁, hζB⟩ := exists_marked_neutral_cyclotomic p h J χ hχσ hχτ hh
    x₀ x₁ rfl rfl
  obtain ⟨tr, htr, _, hReg⟩ :=
    exists_modelH2Trace_bockstein_on_tamePreimage p h J hp s hs χ hχσ hχτ hh
  let V := ZMod p × ZMod p × (Δ → ZMod p)
  let e₀ : H →ₗ[ZMod p] V := AddMonoidHom.toZModLinearMap p
    { toFun := fun c => (c (Additive.ofMul u), c (Additive.ofMul x₀),
        fun δ => c (Additive.ofMul (y δ)))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hν : e₀ ν = (1, 0, 0) := by
    apply Prod.ext hνu
    apply Prod.ext (hνWild x₀ (tameProjection_wildZero p h))
    funext δ
    apply hνWild
    change π (tameSection p h (s δ) * generator p h .wildOne * (tameSection p h (s δ))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, tameProjection_wildOne, mul_one, mul_inv_cancel]
  have hζ : e₀ ζ = (0, 1, 0) := Prod.ext (hζTame _ u hu)
    (Prod.ext hζ₀ (funext fun δ => hζ₁ (s δ)))
  let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
  have hR (b : Δ → ZMod p) : ∃ c : H, e₀ c = (0, 0, b) ∧
      tr (modPBockstein p c) = modelCharacterTrace χR b := by
    obtain ⟨c, hcTame, hc₀, hc₁, hcB⟩ := hReg b
    refine ⟨c, ?_, hcB⟩
    apply Prod.ext (hcTame _ u hu)
    apply Prod.ext (hc₀ 1 x₀ (by simp only [map_one, one_mul, inv_one, mul_one, x₀]))
    funext δ
    change c (Additive.ofMul (y δ)) = b δ
    exact (hc₁ (s δ) (y δ) rfl).trans (congrArg b (hs δ))
  choose reg hRegCoordinates hRegBockstein using hR
  let fromCoordinates (v : V) : H := v.1 • ν + v.2.1 • ζ + reg v.2.2
  have hr (v : V) : e₀ (fromCoordinates v) = v := by
    rcases v with ⟨a, b, c⟩
    change e₀ (a • ν + b • ζ + reg c) = (a, b, c)
    rw [map_add, map_add, map_smul, map_smul, hν, hζ, hRegCoordinates]
    apply Prod.ext
    · change a * 1 + b * 0 + 0 = a
      rw [mul_one, mul_zero, add_zero, add_zero]
    · apply Prod.ext
      · change a * 0 + b * 1 + 0 = b
        rw [mul_zero, mul_one, zero_add, add_zero]
      · funext δ
        change a * 0 + b * 0 + c δ = c δ
        rw [mul_zero, mul_zero, add_zero, zero_add]
  have hCard : Nat.card H = p ^ (Nat.card Δ + 2) :=
    (Nat.card_congr (h1CharacterEquiv (G := X) (p := p))).trans
      (card_openTamePreimage_characters p hp h J χ hχσ hχτ hh)
  let : Finite H := Nat.finite_of_card_ne_zero (by
    rw [hCard]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hCardV : Nat.card V = p ^ (Nat.card Δ + 2) := by
    simp only [V, Nat.card_prod, Nat.card_fun, Nat.card_zmod, pow_add, pow_two]
    ac_rfl
  have hb : Function.Bijective e₀ :=
    (Nat.bijective_iff_surjective_and_card e₀).mpr
      ⟨fun v => ⟨fromCoordinates v, hr v⟩, hCard.trans hCardV.symm⟩
  let e := LinearEquiv.ofBijective e₀ hb
  refine ⟨u, x₀, x₁, e, tr, hu, rfl, rfl, htr, fun _ => rfl, ?_⟩
  intro a
  have ha : fromCoordinates (e a) = a := e.injective (hr (e a))
  calc
    tr (modPBockstein p a) = tr (modPBockstein p (fromCoordinates (e a))) :=
      congrArg (fun c : H => tr (modPBockstein p c)) ha.symm
    _ = modelCharacterTrace χR (e a).2.2 := by
      simp only [fromCoordinates, modPBockstein_add, modPBockstein_smul, hνB, hζB, smul_zero,
        add_zero, zero_add, hRegBockstein]

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ClassFormation
open ProCGroups ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n s : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p f n s g β a b hf
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n s g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ s) (G := X)
local notation "R" => ZMod (p ^ s)

/-- Evaluation at the original Frobenius, the first wild generator, and all
conjugates of the other `n` wild generators is an integral coordinate equivalence
on the full presentation. Its unramified coordinate is the reduction of the same
integral degree and has zero Bockstein. -/
theorem exists_factorial_integral_characterCoordinates
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow s (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow s
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j) :
    let Q : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
    let : CompactSpace X :=
      isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
    ∃ (u : X) (x : Fin (n + 1) → X) (d : Additive X →ₜ+ ZHat)
      (e : H ≃ₗ[R] (R × R × (Fin n → Δ → R))),
      u.val = tameSection p f n s g β a b
        (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k) ∧
      (∀ i, (x i).val = generator p f n s g β a b (.inr i)) ∧
      d (Additive.ofMul u) = 1 ∧
      (∀ y : X, π y.val = 1 → d (Additive.ofMul y) = 0) ∧
      (∀ c : H, e c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
        fun i δ => c (Additive.ofMul
          (MulAut.conjNormal (tameSection p f n s g β a b (reps δ)) (x i.succ))))) ∧
      let ν : H := (zHatReduction (Q : ℕ) Q.pos).comp d
      e ν = (1, 0, 0) ∧ integralBockstein Q ν = 0 := by
  classical
  intro Q instCompact
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  have hDiv : (Q : ℕ) ∣ (p ^ f) ^ s := by
    change p ^ s ∣ (p ^ f) ^ s
    rw [← pow_mul]
    have hExponent : s ≤ f * s := calc
      s = 1 * s := (one_mul s).symm
      _ ≤ f * s := Nat.mul_le_mul_right s hf
    exact pow_dvd_pow p hExponent
  obtain ⟨u, dMul, hu, hdu, hdWild, _, _⟩ :=
    Arithmetic.exists_markedUnramifiedCoordinates (p ^ f) Q s hDiv π
      (tameSection p f n s g β a b)
      (tameProjection_comp_tameSection p f n s g β a b hf) hM k J hJ
  let d : Additive X →ₜ+ ZHat := ⟨dMul.toMonoidHom.toAdditive, dMul.continuous_toFun⟩
  have hdu' : d (Additive.ofMul u) = 1 := congrArg Multiplicative.toAdd hdu
  have hdWild' (y : X) (hy : π y.val = 1) : d (Additive.ofMul y) = 0 :=
    congrArg Multiplicative.toAdd (hdWild y (MonoidHom.mem_ker.mpr hy))
  let ν : H := (zHatReduction (Q : ℕ) Q.pos).comp d
  have hνu : ν (Additive.ofMul u) = 1 := by
    change zHatReduction (Q : ℕ) Q.pos (d (Additive.ofMul u)) = 1
    rw [hdu']
    exact zHatReduction_one _ _
  have hνWild (y : X) (hy : π y.val = 1) : ν (Additive.ofMul y) = 0 := by
    change zHatReduction (Q : ℕ) Q.pos (d (Additive.ofMul y)) = 0
    rw [hdWild' y hy, map_zero]
  let x (i : Fin (n + 1)) : X := ⟨generator p f n s g β a b (.inr i), by
    change π (generator p f n s g β a b (.inr i)) ∈ (J : Subgroup T)
    rw [tameProjection_wild]
    exact (J : Subgroup T).one_mem⟩
  let V := R × R × (Fin n → Δ → R)
  let e₀ : H →ₗ[R] V := AddMonoidHom.toZModLinearMap (p ^ s)
    { toFun := fun c => (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
        fun i δ => c (Additive.ofMul
          (MulAut.conjNormal (tameSection p f n s g β a b (reps δ)) (x i.succ))))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hν : e₀ ν = (1, 0, 0) := by
    apply Prod.ext hνu
    apply Prod.ext (hνWild (x 0) (tameProjection_wild p f n s g β a b hf 0))
    funext i δ
    apply hνWild
    change π (tameSection p f n s g β a b (reps δ) *
      generator p f n s g β a b (.inr i.succ) *
        (tameSection p f n s g β a b (reps δ))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, tameProjection_wild, mul_one, mul_inv_cancel]
  let κ : T →ₜ* Δ := quotientProj J
  let K := (κ.comp π).toMonoidHom.ker
  let inclusion : X →ₜ* K :=
    { toFun := fun y => ⟨y.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr y.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  have hWildCoordinates (c₀ : R) (v : Fin n → Δ → R) :
      ∃ c : H, e₀ c = (0, c₀, v) := by
    obtain ⟨φ, y, hy, hScalar, hRegular, hTame⟩ :=
      exists_cofinal_integral_character p hp f n s hf g β a b κ χ hχσ hχτ hβ c₀ v
    let c : H := h1OfCharacter (φ.comp inclusion)
    have hxy (i : Fin (n + 1)) : inclusion (x i) = y i := Subtype.ext (hy i).symm
    have hconj (t : T) (i : Fin (n + 1)) :
        inclusion (MulAut.conjNormal (tameSection p f n s g β a b t) (x i)) =
          MulAut.conjNormal (tameSection p f n s g β a b t) (y i) := by
      rw [← hxy i]
      rfl
    refine ⟨c, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact hTame (inclusion u) ⟨_, hu⟩
    · change (φ (inclusion (x 0))).toAdd = c₀
      rw [hxy]
      have hOne : MulAut.conjNormal (tameSection p f n s g β a b (1 : T)) (y 0) =
          y 0 := by
        rw [map_one, map_one]
        rfl
      have hScalarOne := hScalar (1 : T)
      rw [hOne, map_one, map_one, Units.val_one, mul_one] at hScalarOne
      exact hScalarOne
    · funext i δ
      change (φ (inclusion
        (MulAut.conjNormal (tameSection p f n s g β a b (reps δ)) (x i.succ)))).toAdd = v i δ
      rw [hconj, hRegular]
      exact congrArg (v i) (hReps δ)
  have hSurjective : Function.Surjective e₀ := by
    rintro ⟨c₁, c₀, v⟩
    obtain ⟨c, hc⟩ := hWildCoordinates c₀ v
    refine ⟨c₁ • ν + c, ?_⟩
    rw [map_add, map_smul, hν, hc]
    apply Prod.ext
    · change c₁ * 1 + 0 = c₁
      rw [mul_one, add_zero]
    · apply Prod.ext
      · change c₁ * 0 + c₀ = c₀
        rw [mul_zero, zero_add]
      · funext i δ
        change c₁ * 0 + v i δ = v i δ
        rw [mul_zero, zero_add]
  have actualCount := card_integral_openTamePreimage_characters
    p hp f n s hf g β a b J χ hχσ hχτ hβ
  have hCard : Nat.card H = (p ^ s) ^ (n * Nat.card Δ + 2) :=
    (Nat.card_congr (h1CharacterEquiv (p := p ^ s) (G := X))).trans actualCount
  let : Finite H := Nat.finite_of_card_ne_zero (by
    rw [hCard]
    exact pow_ne_zero _ (pow_ne_zero s (Fact.out : p.Prime).ne_zero))
  have hCardV : Nat.card V = (p ^ s) ^ (n * Nat.card Δ + 2) := by
    simp only [V, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rw [← pow_mul (p ^ s) (Nat.card Δ) n, Nat.mul_comm (Nat.card Δ) n,
      pow_add, pow_two]
    ac_rfl
  have hBijective : Function.Bijective e₀ :=
    (Nat.bijective_iff_surjective_and_card e₀).mpr
      ⟨hSurjective, hCard.trans hCardV.symm⟩
  let e : H ≃ₗ[R] V := LinearEquiv.ofBijective e₀ hBijective
  exact ⟨u, x, d, e, hu, fun _ => rfl, hdu', hdWild', fun _ => rfl,
    hν, integralBockstein_zHatReduction_eq_zero Q d⟩

end JannsenWingberg.FiniteExtensionModel
