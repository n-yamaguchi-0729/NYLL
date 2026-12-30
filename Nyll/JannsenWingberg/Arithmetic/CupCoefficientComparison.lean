/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
public import Nyll.GaloisCohomology.ProP.DiscreteH2CochainComparison
public import Nyll.GaloisCohomology.Topology.ContinuousCupLow
public import Nyll.GaloisCohomology.Topology.ContinuousH1CocycleSurjectivity

/-! # Comparison of character cups with a trivialized integral coefficient -/

@[expose] public section

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology TopRep
open scoped ContRepresentation

namespace JannsenWingberg.Arithmetic

noncomputable section

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "Z" => trivialIntegralZModPLifted p G
local notation "F" => trivialZModPLifted p G
local notation "Characters" => ContinuousH1ZMod (p := p) (G := G)

/-- A continuous mod-`p` character viewed as a crossed homomorphism to the
lifted integral coefficient. -/
def characterCrossedHom (a : Characters) : CrossedHom Z where
  toFun g := ULift.up (a (Additive.ofMul g))
  continuous_toFun :=
    (continuous_of_discreteTopology : Continuous (@ULift.up (ZMod p))).comp a.continuous_toFun
  map_mul g h := ULift.ext (map_add a (Additive.ofMul g) (Additive.ofMul h))

/-- The integral degree-one class of a continuous mod-`p` character. -/
def integralCharacterClass (a : Characters) : continuousCohomology 1 Z :=
  π Z 1 (characterCrossedHom a).toCocycle

/-- A nonzero continuous mod-`p` character gives a nonzero integral class. -/
theorem integralCharacterClass_ne_zero {a : Characters} (ha : a ≠ 0) :
    integralCharacterClass a ≠ 0 := by
  intro hz
  obtain ⟨d, hd⟩ := exists_boundary_of_π_eq_zero Z 0 (characterCrossedHom a).toCocycle hz
  apply ha
  apply ContinuousAddMonoidHom.ext
  intro g
  change a (Additive.ofMul g.toMul) = 0
  have hinv := congrArg (fun f => f g.toMul) (d.property g.toMul)
  change d.val (g.toMul⁻¹ * g.toMul) = d.val g.toMul at hinv
  rw [inv_mul_cancel] at hinv
  have hd' := congrArg (fun f => f.val 1 g.toMul) hd
  change ((homogeneousCochains Z).d 0 1 d).val 1 g.toMul =
    ((homogeneousCochains Z).iCycles 1 (characterCrossedHom a).toCocycle).val 1 g.toMul at hd'
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.homogeneous_apply,
    (characterCrossedHom a).map_one, sub_zero] at hd'
  rw [congrArg (fun f => f 1 g.toMul) (homogeneousCochains.d_apply Z 0 d)] at hd'
  change d.val g.toMul - d.val 1 = ULift.up (a (Additive.ofMul g.toMul)) at hd'
  rw [← hinv, sub_self] at hd'
  exact (congrArg ULift.down hd').symm

omit [IsTopologicalGroup G] in
private theorem character_sub (a : Characters) (s t : G) :
    a (Additive.ofMul t) - a (Additive.ofMul s) = a (Additive.ofMul (s⁻¹ * t)) := by
  rw [sub_eq_iff_eq_add, add_comm, ← map_add]
  change a (Additive.ofMul t) = a (Additive.ofMul (s * (s⁻¹ * t)))
  rw [mul_inv_cancel_left]

variable [LocallyCompactSpace G]

/-- For a discrete trivialized coefficient, a nonzero integral cup with a character
supplies a nonzero cup of two continuous mod-`p` characters. -/
theorem exists_nonzero_characterCup_of_integralCup
    {M : TopRep.{u} ℤ G} [DiscreteTopology M] (e : ULift.{u} (ZMod p) ≃+ M)
    (hAct : ∀ g : G, ∀ m : M, M.ρ g m = m)
    (pair : Z →ₗ[ℤ] M →ₗ[ℤ] M) (hContinuous : Continuous (fun x : Z × M => pair x.1 x.2))
    (hEquivariant : ∀ (g : G) (x : Z) (m : M), pair ((Z).ρ g x) (M.ρ g m) = M.ρ g (pair x m))
    (hPair : ∀ s t : ZMod p, pair (ULift.up s) (e (ULift.up t)) = e (ULift.up (s * t)))
    (a : Characters) (y : continuousCohomology 1 M)
    (hNonzero : cupOneOne pair hContinuous hEquivariant (integralCharacterClass a) y ≠ 0) :
    ∃ b : Characters, continuousH1CupProductLifted (p := p) (G := G) a b ≠ 0 := by
  obtain ⟨z, rfl⟩ := π_surjective M 1 y
  let c := crossedHomOfCocycle M z
  let b : Characters :=
    { toFun := fun g => (e.symm (c.toFun g.toMul)).down
      map_zero' := by
        change (e.symm (c.toFun 1)).down = 0
        rw [c.map_one, map_zero]
        rfl
      map_add' := fun g h => by
        change (e.symm (c.toFun (g.toMul * h.toMul))).down = _
        rw [c.map_mul, hAct, map_add]
        rfl
      continuous_toFun :=
        (continuous_of_discreteTopology : Continuous (fun m : M => (e.symm m).down)).comp
          c.continuous_toFun }
  refine ⟨b, fun hCup => hNonzero ?_⟩
  change π F 2 (continuousH1CupHomogeneousTwoCocycleLifted a b) = 0 at hCup
  obtain ⟨w, hw⟩ := exists_boundary_of_π_eq_zero F 1
    (continuousH1CupHomogeneousTwoCocycleLifted a b) hCup
  rw [iCycles_continuousH1CupHomogeneousTwoCocycleLifted] at hw
  let w' : (homogeneousCochains M).X 1 := by
    refine ⟨ContinuousMap.curry ⟨fun st : G × G => e (w.val st.1 st.2), ?_⟩, ?_⟩
    · exact (continuous_of_discreteTopology : Continuous e).comp
        ((w.val.continuous.comp continuous_fst).eval continuous_snd)
    · intro g
      ext s t
      change M.ρ g (e (w.val (g⁻¹ * s) (g⁻¹ * t))) = e (w.val s t)
      rw [hAct]
      apply congrArg e
      symm
      have h := homogeneousOneCochainLifted_leftInvariant w g (g⁻¹ * s) (g⁻¹ * t)
      rw [mul_inv_cancel_left, mul_inv_cancel_left] at h
      change (show ULift.{u} (ZMod p) from w.val s t) = w.val (g⁻¹ * s) (g⁻¹ * t) at h
      exact h
  change cupOneOne pair hContinuous hEquivariant (π Z 1 (characterCrossedHom a).toCocycle)
    (π M 1 z) = 0
  rw [cupOneOne_π]
  apply class_zero_of_degreeTwo_boundary _ w'
  rw [iCycles_cupOneOneCocycle, CrossedHom.iCycles_toCocycle]
  apply Subtype.ext
  ext s t r
  have hw' := congrArg (fun f : (homogeneousCochains F).X 2 => f.val s t r) hw
  change ((homogeneousCochains F).d 1 2 w).val s t r =
    (continuousH1CupHomogeneousTwoCochainLifted a b).val s t r at hw'
  rw [congrArg (fun f => f s t r) (homogeneousCochains.d_apply F 1 w),
    continuousH1CupHomogeneousTwoCochainLifted_apply] at hw'
  change w.val t r - (w.val s r - w.val s t) =
    ULift.up (a (Additive.ofMul (s⁻¹ * t)) * b (Additive.ofMul (t⁻¹ * r))) at hw'
  change ((homogeneousCochains M).d 1 2 w').val s t r =
    (cupOneOneCochain pair hContinuous hEquivariant (characterCrossedHom a).homogeneous
      ((homogeneousCochains M).iCycles 1 z)).val s t r
  rw [oneBoundary_apply, cupOneOneCochain_apply, CrossedHom.homogeneous_apply,
    homogeneous_oneCocycle_eq_difference]
  let value (g h : G) : ULift.{u} (ZMod p) := w.val g h
  change value t r - (value s r - value s t) = _ at hw'
  change e (value t r) - (e (value s r) - e (value s t)) =
    pair (ULift.up (a (Additive.ofMul t) - a (Additive.ofMul s))) (c.toFun r - c.toFun t)
  have hb (g : G) : e (ULift.up (b (Additive.ofMul g))) = c.toFun g := e.apply_symm_apply _
  have hdiff : e (ULift.up (b (Additive.ofMul (t⁻¹ * r)))) = c.toFun r - c.toFun t := by
    rw [← character_sub, ← hb r, ← hb t]
    exact map_sub e (ULift.up (b (Additive.ofMul r))) (ULift.up (b (Additive.ofMul t)))
  calc
    _ = e (value t r - (value s r - value s t)) := by simp only [map_sub]
    _ = e (ULift.up (a (Additive.ofMul (s⁻¹ * t)) * b (Additive.ofMul (t⁻¹ * r)))) :=
      congrArg e hw'
    _ = _ := by rw [← hPair, hdiff, character_sub]

end

end JannsenWingberg.Arithmetic
