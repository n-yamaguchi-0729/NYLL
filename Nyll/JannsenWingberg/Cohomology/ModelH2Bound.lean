/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRelatorKernelEvaluation
public import Nyll.JannsenWingberg.Cohomology.RelativeFreeH2
public import Nyll.JannsenWingberg.Cohomology.RelativeFreeRelatorRestrictionModP
public import Nyll.JannsenWingberg.Cohomology.TraceOfRestriction

/-! # The model degree-two dimension bound on a finite tame stage -/

public section

local instance {H T : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group T] [TopologicalSpace T] (π : H →ₜ* T) (J : OpenNormalSubgroup T) :
    IsTopologicalGroup (JannsenWingberg.markedPreimage π J) :=
  inferInstanceAs (IsTopologicalGroup (↥(JannsenWingberg.markedPreimage π J : Subgroup H)))

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p

/-- Every trace-zero profile arises from restriction of an ambient character. -/
theorem ker_trace_le_range_relatorKernelEvaluation_restriction
    (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup T) [Fintype (T ⧸ (J : Subgroup T))]
    (s : T ⧸ (J : Subgroup T) → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let f := fromRelativeFree p h
    let π := tameProjection p h
    let πF := π.comp f
    let fJ := markedRestriction (πE := πF) (πG := π) f rfl J
    LinearMap.ker (modelCharacterTrace ((Units.map PadicInt.toZMod.toMonoidHom).comp χ)) ≤
      LinearMap.range ((relatorKernelEvaluation p h J s).comp
        (invariantKernelCharacterRestriction p fJ.toMonoidHom.ker)) := by
  intro f π πF j
  let U := markedPreimage πF J
  let i := relatorKernelEvaluation p h J s
  let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
  let w := modelCharacterTrace χR
  let kappa := quotientProj J
  let Δ := T ⧸ (J : Subgroup T)
  let I := Subgroup.zpowers (kappa (TamePresentation.tau p))
  let : Fintype I := Fintype.ofFinite I
  let : I.Normal := TamePresentation.normal_zpowers_image_tau p kappa
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J)
  have hGen : Subgroup.closure ((I : Set Δ) ∪ {kappa (TamePresentation.sigma p)}) = ⊤ :=
    TamePresentation.closure_zpowers_tau_union_sigma_eq_top p kappa
      (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J)
  have hCard : Fintype.card I = orderOf (kappa (TamePresentation.tau p)) :=
    (Nat.card_eq_fintype_card.symm).trans (Nat.card_zpowers _)
  have hpe : ¬ p ∣ Fintype.card I := by
    rw [hCard]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (orderOf_map_coprime_of_tame_relation kappa.toMonoidHom
        (TamePresentation.relation p)).symm
  let k := (Fintype.card I : ZMod p)⁻¹
  have hk : k * (Fintype.card I : ZMod p) = 1 :=
    inv_mul_cancel₀ (fun h0 => hpe ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h0))
  let r := invariantKernelCharacterRestriction p j.toMonoidHom.ker
  have hr : LinearMap.ker w ≤ LinearMap.range (i.comp r) := by
    intro a ha
    have ha' : a ∈ LinearMap.range
        (modelCharacterOperator I k χR (kappa (TamePresentation.sigma p))) :=
      (range_modelCharacterOperator_eq_ker_trace I k hk χR _ hGen).symm ▸ ha
    obtain ⟨b, hb⟩ := ha'
    have hk' : k * (orderOf (kappa (TamePresentation.tau p)) : ZMod p) = 1 := hCard ▸ hk
    obtain ⟨c, y, hy, hEval⟩ :=
      exists_cofinal_relator_restriction_modP p h kappa χ hχσ hχτ hh k hk' b
    let U' := (kappa.comp πF).toMonoidHom.ker
    let v : U →ₜ* U' :=
      { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        continuous_toFun := continuous_subtypeVal.subtype_mk _ }
    let c' : ContinuousH1ZMod (p := p) (G := U) :=
      { toFun := fun x => (c (v x.toMul)).toAdd
        map_zero' := by
          change (c (v 1)).toAdd = 0
          rw [map_one, map_one]
          rfl
        map_add' := fun x y => by
          change (c (v (x.toMul * y.toMul))).toAdd = (c (v x.toMul)).toAdd +
            (c (v y.toMul)).toAdd
          rw [map_mul, map_mul]
          rfl
        continuous_toFun := c.continuous_toFun.comp v.continuous_toFun }
    refine ⟨c', ?_⟩
    funext d
    rw [← hb, LinearMap.comp_apply, relatorKernelEvaluation_apply]
    let n := relatorKernelEquiv p h J (MulAut.conjNormal (relativeTameSection p (s d))
      ⟨ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h),
        subset_closedNormalClosure _ (Set.mem_singleton _)⟩)
    change (c (v n.val)).toAdd = _
    have hn : v n.val = MulAut.conjNormal (relativeTameSection p (s d)) y := by
      apply Subtype.ext
      change relativeTameSection p (s d) *
        ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h) *
          (relativeTameSection p (s d))⁻¹ = _
      rw [← hy]
      rfl
    rw [hn, hEval, hs d]
  exact hr

/-- On a finite tame stage carrying the cyclotomic marking, the model has finite continuous
degree-two cohomology of mod-`p` dimension at most one. -/
theorem finite_H2_and_finrank_le_one_on_tamePreimage (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let X := markedPreimage (tameProjection p h) J
    Finite (continuousCohomologyZModPLifted p X 2) ∧
      Module.finrank (ZMod p) (continuousCohomologyZModPLifted p X 2) ≤ 1 := by
  intro X
  let f := fromRelativeFree p h
  let π := tameProjection p h
  let πF := π.comp f
  let U := markedPreimage πF J
  let j : U →ₜ* X := markedRestriction (πE := πF) (πG := π) f rfl J
  have hj : Function.Surjective j :=
    markedRestriction_surjective f (fromRelativeFree_surjective p h) rfl J
  let : CompactSpace U := isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
  let : CompactSpace X := isCompact_iff_compactSpace.mp X.toOpenSubgroup.isClosed.isCompact
  let : T2Space U := inferInstanceAs (T2Space (↥(U : Subgroup (RelativeFree p))))
  let : T2Space X := inferInstanceAs (T2Space (↥(X : Subgroup (Carrier p h))))
  have hU (x : continuousCohomologyZModPLifted p U 2) : x = 0 :=
    continuousH2_relativeFree_openSubgroup_eq_zero p U.toOpenSubgroup x
  obtain ⟨L, hL, _⟩ := exists_injective_h2ToKernelCharacterQuotient j hj hU
  let kappa := quotientProj J
  let Δ := T ⧸ (J : Subgroup T)
  let : Fintype Δ := Fintype.ofFinite Δ
  let s : Δ → T := Quotient.out
  have hs : Function.RightInverse s kappa := Quotient.out_eq
  let i := relatorKernelEvaluation p h J s
  have hi : Function.Injective i := relatorKernelEvaluation_injective p h J s hs
  let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
  let w := modelCharacterTrace χR
  let r := invariantKernelCharacterRestriction p j.toMonoidHom.ker
  have hr : LinearMap.ker w ≤ LinearMap.range (i.comp r) :=
    ker_trace_le_range_relatorKernelEvaluation_restriction p h J s hs χ hχσ hχτ hh
  let : Finite (invariantKernelCharacters p j.toMonoidHom.ker) := Finite.of_injective i hi
  let : Finite (invariantKernelCharacters p j.toMonoidHom.ker ⧸ r.range) :=
    Finite.of_surjective r.range.mkQ r.range.mkQ_surjective
  exact ⟨Finite.of_injective L hL, (LinearMap.finrank_le_finrank_of_injective hL).trans
    (finrank_restriction_quotient_le_one r i w hi hr)⟩

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

/-- Integral trace-zero profiles are actual ambient restrictions for the full
model. The coefficient exponent is independent of the displayed depth. -/
theorem ker_trace_le_range_relatorKernelEvaluation_primePower_restriction
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
    [Fintype (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f))))]
    (reps : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) → TamePresentation.Carrier (p ^ f))
    (hReps : Function.RightInverse reps (quotientProj J))
    (χ : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j) :
    let q := fromRelativeFree p f n depth g β a b
    let π := tameProjection p f n depth g β a b hf
    let πF := π.comp q
    let j := markedRestriction (πE := πF) (πG := π) q rfl J
    LinearMap.ker (modelCharacterTrace χ) ≤
      LinearMap.range ((relatorKernelEvaluation p f n depth hf g β a b J (p ^ k) reps).comp
        (invariantKernelCharacterRestriction (p ^ k) j.toMonoidHom.ker)) := by
  intro q π πF j
  let U := markedPreimage πF J
  let i := relatorKernelEvaluation p f n depth hf g β a b J (p ^ k) reps
  let w := modelCharacterTrace χ
  let κ := quotientProj J
  let Δ := TamePresentation.Carrier (p ^ f) ⧸
    (J : Subgroup (TamePresentation.Carrier (p ^ f)))
  let I := Subgroup.zpowers (κ (TamePresentation.tau (p ^ f)))
  let : Fintype I := Fintype.ofFinite I
  let : I.Normal := TamePresentation.normal_zpowers_image_tau (p ^ f) κ
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J)
  have hGen : Subgroup.closure ((I : Set Δ) ∪ {κ (TamePresentation.sigma (p ^ f))}) = ⊤ :=
    TamePresentation.closure_zpowers_tau_union_sigma_eq_top (p ^ f) κ
      (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J)
  have hCard : Fintype.card I = orderOf (κ (TamePresentation.tau (p ^ f))) :=
    (Nat.card_eq_fintype_card.symm).trans (Nat.card_zpowers _)
  have hpe : ¬ p ∣ Fintype.card I := by
    rw [hCard]
    have hcop := orderOf_map_coprime_of_tame_relation κ.toMonoidHom
      (TamePresentation.relation (p ^ f))
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff hf _ p).mp hcop).symm
  let eu := isUnit_padic_natCast p (Fintype.card I) hpe
  let invOrder : ZMod (p ^ k) := PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p])
  have hk : invOrder * (Fintype.card I : ZMod (p ^ k)) = 1 := by
    have hUnit : (↑eu.unit⁻¹ : ℤ_[p]) * (Fintype.card I : ℤ_[p]) = 1 :=
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans
        (Units.inv_mul eu.unit)
    change PadicInt.toZModPow k (↑eu.unit⁻¹ : ℤ_[p]) *
      (Fintype.card I : ZMod (p ^ k)) = 1
    rw [← map_natCast (PadicInt.toZModPow k), ← map_mul, hUnit, map_one]
  let r := invariantKernelCharacterRestriction (p ^ k) j.toMonoidHom.ker
  intro v hv
  have hv' : v ∈ LinearMap.range
      (modelCharacterOperator I invOrder χ (κ (TamePresentation.sigma (p ^ f)))) :=
    (range_modelCharacterOperator_eq_ker_trace I invOrder hk χ _ hGen).symm ▸ hv
  obtain ⟨u, hu⟩ := hv'
  have hk' : invOrder * (orderOf (κ (TamePresentation.tau (p ^ f))) : ZMod (p ^ k)) = 1 :=
    hCard ▸ hk
  obtain ⟨c, y, hy, hEval⟩ := exists_cofinal_relator_restriction
    p hp f n depth k hf g β a b κ χ hχσ hχτ hβ invOrder hk' u
  let U' := (κ.comp πF).toMonoidHom.ker
  let eU : U →ₜ* U' :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let c' : ContinuousH1ZMod (p := p ^ k) (G := U) :=
    { toFun := fun x => (c (eU x.toMul)).toAdd
      map_zero' := by
        change (c (eU 1)).toAdd = 0
        rw [map_one, map_one]
        rfl
      map_add' := fun x y => by
        change (c (eU (x.toMul * y.toMul))).toAdd = (c (eU x.toMul)).toAdd +
          (c (eU y.toMul)).toAdd
        rw [map_mul, map_mul]
        rfl
      continuous_toFun := c.continuous_toFun.comp eU.continuous_toFun }
  refine ⟨c', ?_⟩
  funext δ
  rw [← hu, LinearMap.comp_apply, relatorKernelEvaluation_apply]
  let z := relatorKernelEquiv p f n depth hf g β a b J
    (MulAut.conjNormal (relativeTameSection p f n (reps δ))
      ⟨relativeWildRelator p f n depth g β a b, subset_closedNormalClosure _ rfl⟩)
  change (c (eU z.val)).toAdd = _
  have hz : eU z.val = MulAut.conjNormal (relativeTameSection p f n (reps δ)) y := by
    apply Subtype.ext
    change relativeTameSection p f n (reps δ) *
      relativeWildRelator p f n depth g β a b * (relativeTameSection p f n (reps δ))⁻¹ = _
    rw [← hy]
    rfl
  rw [hz, hEval, hReps δ]

/-- Every weighted-trace-zero profile is the actual restriction of an ambient
character for the full finite-extension model, with its depth unchanged. -/
theorem ker_trace_le_range_relatorKernelEvaluation_restriction
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
    [Fintype (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f))))]
    (reps : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) → TamePresentation.Carrier (p ^ f))
    (hReps : Function.RightInverse reps (quotientProj J))
    (χ : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) →* (ZMod p)ˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : ZMod p) =
      PadicInt.toZMod (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZMod (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : ZMod p) ^ j) :
    let q := fromRelativeFree p f n depth g β a b
    let π := tameProjection p f n depth g β a b hf
    let πF := π.comp q
    let j := markedRestriction (πE := πF) (πG := π) q rfl J
    LinearMap.ker (modelCharacterTrace χ) ≤
      LinearMap.range ((relatorKernelEvaluation p f n depth hf g β a b J p reps).comp
        (invariantKernelCharacterRestriction p j.toMonoidHom.ker)) := by
  intro q π πF j
  let U := markedPreimage πF J
  let i := relatorKernelEvaluation p f n depth hf g β a b J p reps
  let w := modelCharacterTrace χ
  let κ := quotientProj J
  let Δ := TamePresentation.Carrier (p ^ f) ⧸
    (J : Subgroup (TamePresentation.Carrier (p ^ f)))
  let I := Subgroup.zpowers (κ (TamePresentation.tau (p ^ f)))
  let : Fintype I := Fintype.ofFinite I
  let : I.Normal := TamePresentation.normal_zpowers_image_tau (p ^ f) κ
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J)
  have hGen : Subgroup.closure ((I : Set Δ) ∪ {κ (TamePresentation.sigma (p ^ f))}) = ⊤ :=
    TamePresentation.closure_zpowers_tau_union_sigma_eq_top (p ^ f) κ
      (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J)
  have hCard : Fintype.card I = orderOf (κ (TamePresentation.tau (p ^ f))) :=
    (Nat.card_eq_fintype_card.symm).trans (Nat.card_zpowers _)
  have hpe : ¬ p ∣ Fintype.card I := by
    rw [hCard]
    have hcop := orderOf_map_coprime_of_tame_relation κ.toMonoidHom
      (TamePresentation.relation (p ^ f))
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_pow_right_iff hf _ p).mp hcop).symm
  let k := (Fintype.card I : ZMod p)⁻¹
  have hk : k * (Fintype.card I : ZMod p) = 1 :=
    inv_mul_cancel₀ (fun h0 => hpe ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h0))
  let r := invariantKernelCharacterRestriction p j.toMonoidHom.ker
  intro v hv
  have hv' : v ∈ LinearMap.range
      (modelCharacterOperator I k χ (κ (TamePresentation.sigma (p ^ f)))) :=
    (range_modelCharacterOperator_eq_ker_trace I k hk χ _ hGen).symm ▸ hv
  obtain ⟨u, hu⟩ := hv'
  have hk' : k * (orderOf (κ (TamePresentation.tau (p ^ f))) : ZMod p) = 1 := hCard ▸ hk
  obtain ⟨c, y, hy, hEval⟩ := exists_cofinal_relator_restriction_modP
    p hp f n depth hf g β a b κ χ hχσ hχτ hβ k hk' u
  let U' := (κ.comp πF).toMonoidHom.ker
  let eU : U →ₜ* U' :=
    { toFun := fun x => ⟨x.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let c' : ContinuousH1ZMod (p := p) (G := U) :=
    { toFun := fun x => (c (eU x.toMul)).toAdd
      map_zero' := by
        change (c (eU 1)).toAdd = 0
        rw [map_one, map_one]
        rfl
      map_add' := fun x y => by
        change (c (eU (x.toMul * y.toMul))).toAdd = (c (eU x.toMul)).toAdd +
          (c (eU y.toMul)).toAdd
        rw [map_mul, map_mul]
        rfl
      continuous_toFun := c.continuous_toFun.comp eU.continuous_toFun }
  refine ⟨c', ?_⟩
  funext δ
  rw [← hu, LinearMap.comp_apply, relatorKernelEvaluation_apply]
  let z := relatorKernelEquiv p f n depth hf g β a b J
    (MulAut.conjNormal (relativeTameSection p f n (reps δ))
      ⟨relativeWildRelator p f n depth g β a b, subset_closedNormalClosure _ rfl⟩)
  change (c (eU z.val)).toAdd = _
  have hz : eU z.val = MulAut.conjNormal (relativeTameSection p f n (reps δ)) y := by
    apply Subtype.ext
    change relativeTameSection p f n (reps δ) *
      relativeWildRelator p f n depth g β a b * (relativeTameSection p f n (reps δ))⁻¹ = _
    rw [← hy]
    rfl
  rw [hz, hEval, hReps δ]

/-- The full finite-extension model has finite mod-`p` degree-two cohomology
of dimension at most one on every open tame stage carrying the given marking. -/
theorem finite_H2_and_finrank_le_one_on_tamePreimage
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
    (χ : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) →* (ZMod p)ˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : ZMod p) =
      PadicInt.toZMod (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZMod (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : ZMod p) ^ j) :
    let X := markedPreimage (tameProjection p f n depth g β a b hf) J
    Finite (continuousCohomologyZModPLifted p X 2) ∧
      Module.finrank (ZMod p) (continuousCohomologyZModPLifted p X 2) ≤ 1 := by
  intro X
  let q := fromRelativeFree p f n depth g β a b
  let π := tameProjection p f n depth g β a b hf
  let πF := π.comp q
  let U := markedPreimage πF J
  let j : U →ₜ* X := markedRestriction (πE := πF) (πG := π) q rfl J
  have hj : Function.Surjective j :=
    markedRestriction_surjective q (fromRelativeFree_surjective p f n depth g β a b) rfl J
  let : CompactSpace U := isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
  let : CompactSpace X := isCompact_iff_compactSpace.mp X.toOpenSubgroup.isClosed.isCompact
  let : T2Space U := inferInstanceAs (T2Space (↥(U : Subgroup (RelativeFree p f n))))
  let : T2Space X := inferInstanceAs (T2Space (↥(X : Subgroup (Carrier p f n depth g β a b))))
  have hU (x : continuousCohomologyZModPLifted p U 2) : x = 0 :=
    continuousH2_openSubgroup_eq_zero_of_finite_pGroup_lifts p
      (fun u hu hP v => exists_relativeFree_lift_of_finite_pGroup_kernel p f n hf u hu hP v)
      U.toOpenSubgroup x
  obtain ⟨L, hL, _⟩ := exists_injective_h2ToKernelCharacterQuotient j hj hU
  let κ := quotientProj J
  let Δ := TamePresentation.Carrier (p ^ f) ⧸
    (J : Subgroup (TamePresentation.Carrier (p ^ f)))
  let : Fintype Δ := Fintype.ofFinite Δ
  let reps : Δ → TamePresentation.Carrier (p ^ f) := Quotient.out
  have hReps : Function.RightInverse reps κ := Quotient.out_eq
  let i := relatorKernelEvaluation p f n depth hf g β a b J p reps
  have hi : Function.Injective i :=
    relatorKernelEvaluation_injective p f n depth hf g β a b J p reps hReps
  let w := modelCharacterTrace χ
  let r := invariantKernelCharacterRestriction p j.toMonoidHom.ker
  have hr : LinearMap.ker w ≤ LinearMap.range (i.comp r) :=
    ker_trace_le_range_relatorKernelEvaluation_restriction
      p hp f n depth hf g β a b J reps hReps χ hχσ hχτ hβ
  let : Finite (invariantKernelCharacters p j.toMonoidHom.ker) := Finite.of_injective i hi
  let : Finite (invariantKernelCharacters p j.toMonoidHom.ker ⧸ r.range) :=
    Finite.of_surjective r.range.mkQ r.range.mkQ_surjective
  exact ⟨Finite.of_injective L hL, (LinearMap.finrank_le_finrank_of_injective hL).trans
    (finrank_restriction_quotient_le_one r i w hi hr)⟩

end JannsenWingberg.FiniteExtensionModel
