/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelH2Trace
public import Nyll.JannsenWingberg.Cohomology.ModelRelatorKernelEvaluation
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
import Nyll.JannsenWingberg.Cohomology.H2KernelCharacterQuotient
import Nyll.JannsenWingberg.Cohomology.RelativeFreeRegularLift
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # The model Bockstein on the regular character coordinates -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

universe u v

private theorem exists_descended_character (Q : ℕ)
    {U : Type u} [Group U] [TopologicalSpace U] [CompactSpace U]
    {X : Type v} [Group X] [TopologicalSpace X] [T2Space X]
    (j : U →ₜ* X) (hj : Function.Surjective j)
    (c : ContinuousH1ZMod (p := Q) (G := U))
    (hc : invariantKernelCharacterRestriction Q j.toMonoidHom.ker c = 0) :
    ∃ a : ContinuousH1ZMod (p := Q) (G := X),
      ∀ x : U, a (Additive.ofMul (j x)) = c (Additive.ofMul x) := by
  let K := j.toMonoidHom.ker
  let j₀ := j.toMonoidHom.toAdditive
  have hj₀ : Function.Surjective j₀ := hj
  have hker : j₀.ker ≤ c.toAddMonoidHom.ker := by
    intro x hx
    let n : K := ⟨x.toMul, hx⟩
    exact congrArg (fun ψ : invariantKernelCharacters Q K => ψ.val (Additive.ofMul n)) hc
  let a₀ := j₀.liftOfSurjective hj₀ ⟨c.toAddMonoidHom, hker⟩
  have ha (x : Additive U) : a₀ (j₀ x) = c x :=
    AddMonoidHom.liftOfRightInverse_comp_apply (f := j₀)
      (Function.surjInv hj₀) (Function.rightInverse_surjInv hj₀) ⟨c.toAddMonoidHom, hker⟩ x
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hj j.continuous_toFun
  have hac : Continuous a₀ := hquot.continuous_iff.mpr
    (c.continuous_toFun.congr fun x => (ha (Additive.ofMul x)).symm)
  exact ⟨⟨a₀, hac⟩, fun x => ha (Additive.ofMul x)⟩

end JannsenWingberg

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "φ" => fromRelativeFree p h
local notation "π" => tameProjection p h
local notation "πF" => ContinuousMonoidHom.comp (tameProjection p h) (fromRelativeFree p h)
local notation "U" => markedPreimage πF J
local notation "X" => markedPreimage π J
local notation "j" => markedRestriction (πE := πF) (πG := π) φ rfl J
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom j)
local notation "r" => ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)

local instance {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ψ : H →ₜ* T) (J₀ : OpenNormalSubgroup T) : IsTopologicalGroup (markedPreimage ψ J₀) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage ψ J₀ : Subgroup H)))

private theorem fromRelativeFree_relativeTameSection (t : T) :
    φ (relativeTameSection p t) = tameSection p h t := by
  have hs : (φ).comp (relativeTameSection p) = tameSection p h := by
    apply TamePresentation.hom_ext
    · change φ (relativeTameSection p (TamePresentation.sigma p)) = _
      rw [relativeTameSection_sigma, tameSection_frobenius]
      exact fromRelativeFree_mk p h _
    · change φ (relativeTameSection p (TamePresentation.tau p)) = _
      rw [relativeTameSection_tau, tameSection_inertia]
      exact fromRelativeFree_mk p h _
  exact DFunLike.congr_fun hs t

private theorem exists_relative_mark_lift (x : X) (y : RelativeFree p) (hy : φ y = x.val) :
    ∃ u : U, u.val = y ∧ j u = x := by
  have hu : y ∈ (U : Subgroup (RelativeFree p)) := by
    change π (φ y) ∈ (J : Subgroup T)
    rw [hy]
    exact x.property
  exact ⟨⟨y, hu⟩, rfl, Subtype.ext hy⟩

/-- Every regular profile has a marked degree-one character whose Bockstein lift has
that profile on the actual kernel relator conjugates. -/
theorem exists_cofinal_regular_cocycleLift (hp : 2 < p)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J)) (b : Δ → ZMod p) :
    ∃ a : ContinuousH1ZMod (p := p) (G := X),
      (∀ (t : T) (x : X), x.val = tameSection p h t → a (Additive.ofMul x) = 0) ∧
      (∀ (t : T) (x : X), x.val =
        tameSection p h t * generator p h .wildZero * (tameSection p h t)⁻¹ →
        a (Additive.ofMul x) = 0) ∧
      (∀ (t : T) (x : X), x.val =
        tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        a (Additive.ofMul x) = b (quotientProj J t)) ∧
      ∃ (l : U →ₜ* H2CocycleExtension (modPBocksteinCocycle p a))
        (hl : (H2CocycleExtension.projection (modPBocksteinCocycle p a)).comp l = j),
        relatorKernelEvaluation p h J s
          (invariantKernelCharacterOfLift j (modPBocksteinCocycle p a) l hl) = b := by
  let κ := quotientProj J
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let B (δ : Δ) : ZMod (p ^ 2) := (b δ).val
  have hB (δ : Δ) : modPSquareReduction p (B δ) = b δ :=
    (map_natCast (modPSquareReduction p) _).trans (ZMod.natCast_zmod_val (b δ))
  have hMulB (δ : Δ) : (p : ZMod (p ^ 2)) * B δ = modPSquareInclusion p (b δ) := by
    calc
      _ = ((p * (b δ).val : ℕ) : ZMod (p ^ 2)) := (Nat.cast_mul _ _).symm
      _ = modPSquareInclusion p (b δ) := (modPSquareInclusion_natCast p _).symm.trans
        (congrArg (modPSquareInclusion p) (ZMod.natCast_zmod_val (b δ)))
  obtain ⟨c₀, ht, hx₀, hx₁, hr⟩ := exists_cofinal_regular_coefficientLift p h hp 2 κ B
  let U₀ := (κ.comp πF).toMonoidHom.ker
  let v : U →ₜ* U₀ :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let c := c₀.comp (⟨v.toMonoidHom.toAdditive, v.continuous_toFun⟩ : Additive U →ₜ+ Additive U₀)
  let red : ZMod (p ^ 2) →ₜ+ ZMod p :=
    ⟨(modPSquareReduction p).toAddMonoidHom, continuous_of_discreteTopology⟩
  let d := red.comp c
  let n (δ : Δ) : K := relatorKernelEquiv p h J (MulAut.conjNormal (relativeTameSection p (s δ))
    ⟨r, subset_closedNormalClosure _ (Set.mem_singleton r)⟩)
  have hrel (δ : Δ) : c (Additive.ofMul (n δ).val) = (p : ZMod (p ^ 2)) * B δ := by
    change c₀ (Additive.ofMul (v (n δ).val)) = _
    exact (hr (s δ) (v (n δ).val) rfl).trans (congrArg ((p : ZMod (p ^ 2)) * ·)
      (congrArg B (hs δ)))
  have hd : invariantKernelCharacterRestriction p K d = 0 := by
    apply relatorKernelEvaluation_injective p h J s hs
    rw [map_zero]
    funext δ
    rw [relatorKernelEvaluation_apply]
    change modPSquareReduction p (c (Additive.ofMul (n δ).val)) = 0
    rw [hrel, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  let : CompactSpace U := isCompact_iff_compactSpace.mp (U).toOpenSubgroup.isClosed.isCompact
  let : T2Space X := inferInstanceAs (T2Space (↥(X : Subgroup (Carrier p h))))
  have hj : Function.Surjective j :=
    markedRestriction_surjective φ (fromRelativeFree_surjective p h) rfl J
  obtain ⟨a, ha⟩ := exists_descended_character p j hj d hd
  obtain ⟨l, hl, hleft⟩ := exists_modPBocksteinCocycle_lift p j a c (fun x => (ha x).symm)
  refine ⟨a, ?_, ?_, ?_, l, hl, ?_⟩
  · intro t x hx
    obtain ⟨u, hu, rfl⟩ := exists_relative_mark_lift p h J x (relativeTameSection p t)
      ((fromRelativeFree_relativeTameSection p h t).trans hx.symm)
    rw [ha u]
    change modPSquareReduction p (c₀ (Additive.ofMul (v u))) = 0
    rw [ht t (v u) hu, map_zero]
  · intro t x hx
    obtain ⟨u, hu, rfl⟩ := exists_relative_mark_lift p h J x
      (relativeTameSection p t * relativeGenerator p .wildZero * (relativeTameSection p t)⁻¹) (by
        rw [hx, map_mul, map_mul, map_inv, fromRelativeFree_relativeTameSection]
        rfl)
    rw [ha u]
    change modPSquareReduction p (c₀ (Additive.ofMul (v u))) = 0
    rw [hx₀ t (v u) hu, map_zero]
  · intro t x hx
    obtain ⟨u, hu, rfl⟩ := exists_relative_mark_lift p h J x
      (relativeTameSection p t * relativeGenerator p .wildOne * (relativeTameSection p t)⁻¹) (by
        rw [hx, map_mul, map_mul, map_inv, fromRelativeFree_relativeTameSection]
        rfl)
    rw [ha u]
    change modPSquareReduction p (c₀ (Additive.ofMul (v u))) = b (κ t)
    rw [hx₁ t (v u) hu, hB]
  · funext δ
    rw [relatorKernelEvaluation_apply]
    change (l (n δ).val).left.down = b δ
    apply modPSquareInclusion_injective p
    rw [hleft, hrel, hMulB]

/-- The Bockstein trace is the weighted sum of the regular profile. Every trace value
is realized by a marked regular character, so the model Bockstein is onto. -/
theorem exists_modelH2Trace_bockstein_on_tamePreimage (hp : 2 < p) [Fintype Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J)) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    letI : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
    let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
    ∃ tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p,
      Function.Injective tr ∧ Function.Surjective (modPBockstein (G := X) p) ∧
      ∀ b : Δ → ZMod p, ∃ a : ContinuousH1ZMod (p := p) (G := X),
        (∀ (t : T) (x : X), x.val = tameSection p h t → a (Additive.ofMul x) = 0) ∧
        (∀ (t : T) (x : X), x.val =
          tameSection p h t * generator p h .wildZero * (tameSection p h t)⁻¹ →
          a (Additive.ofMul x) = 0) ∧
        (∀ (t : T) (x : X), x.val =
          tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
          a (Additive.ofMul x) = b (quotientProj J t)) ∧
        tr (modPBockstein p a) = modelCharacterTrace χR b := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
  intro χR
  obtain ⟨tr, htr, heval⟩ :=
    exists_injective_modelH2Trace_on_tamePreimage p hp h J s hs χ hχσ hχτ hh
  refine ⟨tr, htr, ?_, fun b => ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := modelCharacterTrace_surj χR (tr x)
    obtain ⟨a, _, _, _, l, hl, ha⟩ := exists_cofinal_regular_cocycleLift p h J hp s hs b
    refine ⟨a, htr ?_⟩
    rw [modPBockstein, heval (modPBocksteinCocycle p a) l hl, ha, hb]
  · obtain ⟨a, ht, h₀, h₁, l, hl, ha⟩ := exists_cofinal_regular_cocycleLift p h J hp s hs b
    refine ⟨a, ht, h₀, h₁, ?_⟩
    rw [modPBockstein, heval (modPBocksteinCocycle p a) l hl, ha]

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "φ" => fromRelativeFree p f n depth g β a b
local notation "π" => tameProjection p f n depth g β a b hf
local notation "πF" => ContinuousMonoidHom.comp π φ
local notation "U" => (markedPreimage (ContinuousMonoidHom.comp
  (tameProjection p f n depth g β a b hf) (fromRelativeFree p f n depth g β a b)) J :
    Subgroup (RelativeFree p f n))
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "j" => markedRestriction (πE := πF) (πG := π) φ rfl J
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom j)
local notation "r" => relativeWildRelator p f n depth g β a b

private theorem integral_reduction_trivial_on_relatorKernel
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (Q : ℕ+) (c : Additive U →ₜ+ ZMod ((Q : ℕ) ^ 2)) (A : Δ → ZMod (Q : ℕ)) :
    let rK (δ : Δ) : K := relatorKernelEquiv p f n depth hf g β a b J
      (MulAut.conjNormal (relativeTameSection p f n (reps δ))
        ⟨r, subset_closedNormalClosure _ (Set.mem_singleton r)⟩)
    let red : ZMod ((Q : ℕ) ^ 2) →ₜ+ ZMod (Q : ℕ) :=
      ⟨(integralSquareReduction Q).toAddMonoidHom, continuous_of_discreteTopology⟩
    (∀ δ : Δ, c (Additive.ofMul (rK δ).val) = integralSquareInclusion Q (A δ)) →
      invariantKernelCharacterRestriction (Q : ℕ) K (red.comp c) = 0 := by
  intro rK red hRel
  apply relatorKernelEvaluation_injective p f n depth hf g β a b J
    (Q : ℕ) reps hReps
  rw [map_zero]
  funext δ
  rw [relatorKernelEvaluation_apply]
  change integralSquareReduction Q (c (Additive.ofMul (rK δ).val)) = 0
  rw [hRel]
  apply (AddMonoidHom.mem_ker (f := (integralSquareReduction Q).toAddMonoidHom)).mp
  rw [integralSquareReduction_ker]
  exact ⟨A δ, rfl⟩

/-- Every regular profile lifts into the actual integral Bockstein extension
on the original full tame preimage. The same original relator evaluates to the
first regular profile. The construction uses no higher-depth congruence for
`β`, and retains every tame and wild marking. -/
theorem exists_cofinal_integral_regular_cocycleLift
    (hp : 2 < p) (hn : 0 < n)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J)) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let : CompactSpace X :=
      isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
    ∀ A : Fin n → Δ → ZMod (Q : ℕ),
    ∃ α : ContinuousH1ZMod (p := (Q : ℕ)) (G := X),
      (∀ (t : T) (x : X), x.val = tameSection p f n depth g β a b t →
        α (Additive.ofMul x) = 0) ∧
      (∀ (t : T) (x : X), x.val =
        tameSection p f n depth g β a b t * generator p f n depth g β a b (.inr 0) *
          (tameSection p f n depth g β a b t)⁻¹ → α (Additive.ofMul x) = 0) ∧
      (∀ (i : Fin n) (t : T) (x : X), x.val =
        tameSection p f n depth g β a b t * generator p f n depth g β a b (.inr i.succ) *
          (tameSection p f n depth g β a b t)⁻¹ →
        α (Additive.ofMul x) = A i (quotientProj J t)) ∧
      ∃ (l : U →ₜ* H2CocycleExtension (integralBocksteinCocycle Q α))
        (hl : (H2CocycleExtension.projection (integralBocksteinCocycle Q α)).comp l = j),
        relatorKernelEvaluation p f n depth hf g β a b J (Q : ℕ) reps
          (invariantKernelCharacterOfLift (p := (Q : ℕ)) («U» := U) (Z := X)
            j (integralBocksteinCocycle (G := X) Q α) l hl) =
            A ⟨0, hn⟩ := by
  intro Q instCompact A
  let κ := quotientProj J
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  let B (i : Fin n) (δ : Δ) : ZMod (p ^ (depth * 2)) := (A i δ).val
  let e₂ : ZMod (p ^ (depth * 2)) ≃+* ZMod ((Q : ℕ) ^ 2) :=
    ZMod.ringEquivCongr (show p ^ (depth * 2) = (Q : ℕ) ^ 2 from pow_mul p depth 2)
  have hB (i : Fin n) (δ : Δ) : integralSquareReduction Q (e₂ (B i δ)) = A i δ := by
    change integralSquareReduction Q (e₂ ((A i δ).val : ZMod (p ^ (depth * 2)))) = A i δ
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
  have hMulB (i : Fin n) (δ : Δ) :
      e₂ ((p ^ depth : ZMod (p ^ (depth * 2))) * B i δ) =
        integralSquareInclusion Q (A i δ) := by
    rw [map_mul, map_pow, map_natCast]
    change (p ^ depth : ZMod ((Q : ℕ) ^ 2)) *
      e₂ ((A i δ).val : ZMod (p ^ (depth * 2))) = _
    rw [map_natCast, ← Nat.cast_pow]
    change ((Q : ℕ) : ZMod ((Q : ℕ) ^ 2)) * (A i δ).val = _
    exact (Nat.cast_mul (Q : ℕ) (A i δ).val).symm.trans
      ((integralSquareInclusion_natCast Q (A i δ).val).symm.trans
        (congrArg (integralSquareInclusion Q) (ZMod.natCast_zmod_val (A i δ))))
  obtain ⟨c₀, hTame, hZero, hReg, hRel⟩ := exists_cofinal_regular_coefficientLift
    p f n depth hf g β a b hp hn (depth * 2) κ B
  let U₀ := (κ.comp πF).toMonoidHom.ker
  let v : U →ₜ* U₀ :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let vA : Additive U →ₜ+ Additive U₀ := ⟨v.toMonoidHom.toAdditive, v.continuous_toFun⟩
  let eA : ZMod (p ^ (depth * 2)) →ₜ+ ZMod ((Q : ℕ) ^ 2) :=
    ⟨e₂.toAddMonoidHom, continuous_of_discreteTopology⟩
  let c := eA.comp (c₀.comp vA)
  let red : ZMod ((Q : ℕ) ^ 2) →ₜ+ ZMod (Q : ℕ) :=
    ⟨(integralSquareReduction Q).toAddMonoidHom, continuous_of_discreteTopology⟩
  let d := red.comp c
  let rK (δ : Δ) : K := relatorKernelEquiv p f n depth hf g β a b J
    (MulAut.conjNormal (relativeTameSection p f n (reps δ))
      ⟨r, subset_closedNormalClosure _ (Set.mem_singleton r)⟩)
  have hr (δ : Δ) : c (Additive.ofMul (rK δ).val) =
      integralSquareInclusion Q (A ⟨0, hn⟩ δ) := by
    change e₂ (c₀ (Additive.ofMul (v (rK δ).val))) = _
    rw [hRel (reps δ) (v (rK δ).val) rfl, hReps δ]
    exact hMulB ⟨0, hn⟩ δ
  have hKernel := integral_reduction_trivial_on_relatorKernel
    p f n depth hf g β a b J reps hReps Q c (A ⟨0, hn⟩) hr
  have hd : invariantKernelCharacterRestriction (Q : ℕ) K d = 0 := hKernel
  let : CompactSpace U :=
    isCompact_iff_compactSpace.mp (markedPreimage πF J).toOpenSubgroup.isClosed.isCompact
  have hj : Function.Surjective j :=
    markedRestriction_surjective φ (fromRelativeFree_surjective p f n depth g β a b) rfl J
  obtain ⟨α, hα⟩ := exists_descended_character (Q : ℕ) j hj d hd
  obtain ⟨l, hl, hLeft⟩ :=
    exists_integralBocksteinCocycle_lift (G := X) Q j α c (fun x => (hα x).symm)
  have hSection (t : T) : φ (relativeTameSection p f n t) =
      tameSection p f n depth g β a b t := by
    have hSec : (φ).comp (relativeTameSection p f n) = tameSection p f n depth g β a b := by
      apply TamePresentation.hom_ext
      · change φ (relativeTameSection p f n (TamePresentation.sigma (p ^ f))) = _
        rw [relativeTameSection_sigma, tameSection_frobenius]
        exact fromRelativeFree_mk p f n depth g β a b _
      · change φ (relativeTameSection p f n (TamePresentation.tau (p ^ f))) = _
        rw [relativeTameSection_tau, tameSection_inertia]
        exact fromRelativeFree_mk p f n depth g β a b _
    exact DFunLike.congr_fun hSec t
  have hLift (x : X) (y : RelativeFree p f n) (hy : φ y = x.val) :
      ∃ u : U, u.val = y ∧ j u = x := by
    have hu : y ∈ U := by
      change π (φ y) ∈ (J : Subgroup T)
      rw [hy]
      exact x.property
    exact ⟨⟨y, hu⟩, rfl, Subtype.ext hy⟩
  refine ⟨α, ?_, ?_, ?_, l, hl, ?_⟩
  · intro t x hx
    obtain ⟨u, hu, rfl⟩ := hLift x (relativeTameSection p f n t) ((hSection t).trans hx.symm)
    rw [hα u]
    change integralSquareReduction Q (e₂ (c₀ (Additive.ofMul (v u)))) = 0
    rw [hTame t (v u) hu, map_zero, map_zero]
  · intro t x hx
    obtain ⟨u, hu, rfl⟩ := hLift x
      (relativeTameSection p f n t * relativeGenerator p f n (.inr 0) *
        (relativeTameSection p f n t)⁻¹) (by
          rw [hx, map_mul, map_mul, map_inv, hSection]
          rfl)
    rw [hα u]
    change integralSquareReduction Q (e₂ (c₀ (Additive.ofMul (v u)))) = 0
    rw [hZero t (v u) hu, map_zero, map_zero]
  · intro i t x hx
    obtain ⟨u, hu, rfl⟩ := hLift x
      (relativeTameSection p f n t * relativeGenerator p f n (.inr i.succ) *
        (relativeTameSection p f n t)⁻¹) (by
          rw [hx, map_mul, map_mul, map_inv, hSection]
          rfl)
    rw [hα u]
    change integralSquareReduction Q (e₂ (c₀ (Additive.ofMul (v u)))) = A i (κ t)
    rw [hReg i t (v u) hu, hB]
  · funext δ
    rw [relatorKernelEvaluation_apply]
    change (l (rK δ).val).left.down = A ⟨0, hn⟩ δ
    apply integralSquareInclusion_injective Q
    rw [hLeft, hr]

end JannsenWingberg.FiniteExtensionModel
