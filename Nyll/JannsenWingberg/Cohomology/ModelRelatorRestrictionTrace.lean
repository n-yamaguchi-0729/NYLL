/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRelatorKernelEvaluation
public import Nyll.JannsenWingberg.Cohomology.RelativeFreeRelatorTrace

/-! # Trace vanishing for the actual invariant-kernel restriction map -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime]
local notation "T" => TamePresentation.Carrier p

/-- The weighted trace vanishes on the range of the actual invariant-kernel restriction map
after evaluating the relator conjugates of an open tame stage. -/
theorem range_relatorKernelEvaluation_restriction_le_ker_trace (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) [Fintype (T ⧸ (J : Subgroup T))]
    (s : T ⧸ (J : Subgroup T) → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let f := fromRelativeFree p h
    let π := tameProjection p h
    let πF := π.comp f
    let fJ := markedRestriction (πE := πF) (πG := π) f rfl J
    LinearMap.range ((relatorKernelEvaluation p h J s).comp
      (invariantKernelCharacterRestriction p fJ.toMonoidHom.ker)) ≤
      LinearMap.ker (modelCharacterTrace ((Units.map PadicInt.toZMod.toMonoidHom).comp χ)) := by
  intro f π πF fJ
  rintro _ ⟨c, rfl⟩
  let κ := quotientProj J
  let U := markedPreimage πF J
  let U' := (κ.comp πF).toMonoidHom.ker
  have hMem (x : U') : x.val ∈ U := by
    change πF x.val ∈ (J : Subgroup T)
    exact (quotientProj_eq_one_iff (U := J)).mp
      (show κ (πF x.val) = 1 from MonoidHom.mem_ker.mp x.property)
  let v : U' →ₜ* U :=
    { toFun := fun x => ⟨x.val, hMem x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk hMem }
  let c' : U' →ₜ* Multiplicative (ZMod p) := (characterOfH1 c).comp v
  let a₀ := ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
  let a : closedNormalClosure ({a₀} : Set (RelativeFree p)) :=
    ⟨a₀, subset_closedNormalClosure _ (Set.mem_singleton _)⟩
  let b := relatorKernelEquiv p h J a
  let y : U' := ⟨b.val.val,
    MonoidHom.mem_ker.mpr ((quotientProj_eq_one_iff (U := J)).mpr b.val.property)⟩
  have hy : y.val = a₀ := relatorKernelEquiv_coe p h J a
  have hProfile : ((relatorKernelEvaluation p h J s).comp
        (invariantKernelCharacterRestriction p fJ.toMonoidHom.ker)) c =
      fun δ => (c' (MulAut.conjNormal (relativeTameSection p (s δ)) y)).toAdd := by
    funext δ
    rw [LinearMap.comp_apply, relatorKernelEvaluation_apply]
    let d := relatorKernelEquiv p h J (MulAut.conjNormal (relativeTameSection p (s δ)) a)
    change c (Additive.ofMul d.val) =
      c (Additive.ofMul (v (MulAut.conjNormal (relativeTameSection p (s δ)) y)))
    have hd : d.val = v (MulAut.conjNormal (relativeTameSection p (s δ)) y) := by
      apply Subtype.ext
      exact relatorKernelEquiv_coe p h J (MulAut.conjNormal (relativeTameSection p (s δ)) a)
    rw [hd]
  rw [LinearMap.mem_ker, hProfile]
  exact cofinal_relator_restriction_trace_eq_zero p h hp κ s hs χ hχσ hχτ hh c' y hy

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ProCGroups ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

/-- The actual integral restriction image lies in the weighted trace kernel
for the full model and the same specified tame quotient. -/
theorem range_relatorKernelEvaluation_primePower_restriction_le_ker_trace
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (hkd : k ≤ depth) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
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
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j) :
    let q := fromRelativeFree p f n depth g β a b
    let π := tameProjection p f n depth g β a b hf
    let πF := π.comp q
    let qJ := markedRestriction (πE := πF) (πG := π) q rfl J
    LinearMap.range ((relatorKernelEvaluation p f n depth hf g β a b J (p ^ k) reps).comp
      (invariantKernelCharacterRestriction (p ^ k) qJ.toMonoidHom.ker)) ≤
      LinearMap.ker (modelCharacterTrace χ) := by
  intro q π πF qJ
  rintro _ ⟨c, rfl⟩
  let T := TamePresentation.Carrier (p ^ f)
  let κ := quotientProj J
  let U := markedPreimage πF J
  let U' := (κ.comp πF).toMonoidHom.ker
  have hMem (x : U') : x.val ∈ U := by
    change πF x.val ∈ (J : Subgroup T)
    exact (quotientProj_eq_one_iff (U := J)).mp
      (show κ (πF x.val) = 1 from MonoidHom.mem_ker.mp x.property)
  let v : U' →ₜ* U :=
    { toFun := fun x => ⟨x.val, hMem x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk hMem }
  let c' : U' →ₜ* Multiplicative (ZMod (p ^ k)) := (characterOfH1 c).comp v
  let r₀ := relativeWildRelator p f n depth g β a b
  let rN : closedNormalClosure ({r₀} : Set (RelativeFree p f n)) :=
    ⟨r₀, subset_closedNormalClosure _ (Set.mem_singleton _)⟩
  let rK := relatorKernelEquiv p f n depth hf g β a b J rN
  let y : U' := ⟨rK.val.val,
    MonoidHom.mem_ker.mpr ((quotientProj_eq_one_iff (U := J)).mpr rK.val.property)⟩
  have hy : y.val = r₀ := relatorKernelEquiv_coe p f n depth hf g β a b J rN
  have hProfile : ((relatorKernelEvaluation p f n depth hf g β a b J (p ^ k) reps).comp
        (invariantKernelCharacterRestriction (p ^ k) qJ.toMonoidHom.ker)) c =
      fun δ => (c' (MulAut.conjNormal (relativeTameSection p f n (reps δ)) y)).toAdd := by
    funext δ
    rw [LinearMap.comp_apply, relatorKernelEvaluation_apply]
    let rδ := relatorKernelEquiv p f n depth hf g β a b J
      (MulAut.conjNormal (relativeTameSection p f n (reps δ)) rN)
    change c (Additive.ofMul rδ.val) =
      c (Additive.ofMul (v (MulAut.conjNormal (relativeTameSection p f n (reps δ)) y)))
    have hδ : rδ.val = v (MulAut.conjNormal (relativeTameSection p f n (reps δ)) y) := by
      apply Subtype.ext
      exact relatorKernelEquiv_coe p f n depth hf g β a b J
        (MulAut.conjNormal (relativeTameSection p f n (reps δ)) rN)
    rw [hδ]
  rw [LinearMap.mem_ker, hProfile]
  exact cofinal_relator_restriction_primePower_trace_eq_zero
    p hp f n depth k hf hkd g β a b κ reps hReps χ hχσ hχτ hβ c' y hy

end JannsenWingberg.FiniteExtensionModel
