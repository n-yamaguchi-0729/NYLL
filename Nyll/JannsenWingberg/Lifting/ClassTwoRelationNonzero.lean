/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.CharacterCupSkew
public import Nyll.JannsenWingberg.Lifting.FiniteScalarCentralLift

/-! # Nonvanishing of the relation in the class-two presentation -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open scoped BigOperators

noncomputable section

variable {p d : ℕ} [Fact p.Prime]
local notation "R" => ZMod p
local notation "V" => Multiplicative (Fin d → R)
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
local notation "W" => (Fin d ⊕ P) → R

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
local notation "H" => ContinuousH1ZMod (p := p) (G := G)

attribute [local instance] continuousH1ZModModule

/-- The coordinate characters of a marking with the first closed kernel span all
continuous mod-`p` characters. -/
theorem exists_coordinateCharacter_expansion
    (r : G →ₜ* V) (hr : Function.Surjective r)
    (hKer : r.toMonoidHom.ker = closedPowerCommutator p G) (c : H) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    ∃ b : Fin d → R, c = ∑ i, b i • a i := by
  classical
  intro a
  let cₘ := characterOfH1 c
  have hK : r.toMonoidHom.ker ≤ cₘ.toMonoidHom.ker :=
    hKer.le.trans (closedPowerCommutator_le_character_ker cₘ)
  let D : {f : G →* Multiplicative R // r.toMonoidHom.ker ≤ f.ker} := ⟨cₘ.toMonoidHom, hK⟩
  let f := r.toMonoidHom.liftOfSurjective hr D
  have hf (x : G) : f (r x) = cₘ x := DFunLike.congr_fun
    (r.toMonoidHom.liftOfRightInverse_comp (Function.surjInv hr)
      (Function.rightInverse_surjInv hr) D) x
  let ψ : (Fin d → R) →ₗ[R] R := AddMonoidHom.toZModLinearMap p
    { toFun := fun v => (f (Multiplicative.ofAdd v)).toAdd
      map_zero' := by rw [ofAdd_zero, map_one, toAdd_one]
      map_add' := fun v w => by rw [ofAdd_add, map_mul, toAdd_mul] }
  let B := Pi.basisFun R (Fin d)
  let b (i : Fin d) := ψ (B i)
  refine ⟨b, ContinuousAddMonoidHom.ext fun v => ?_⟩
  let ev : H →ₗ[R] R := AddMonoidHom.toZModLinearMap p
    { toFun := fun c => c v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let x := (r v.toMul).toAdd
  have hψ : ψ x = c v := congrArg Multiplicative.toAdd (hf v.toMul)
  have ha (i : Fin d) : ev (a i) = x i := by
    change a i v = x i
    simp only [a, continuousH1ZModRestriction_apply]
    exact (finiteCoordinateCharacter_apply i _).trans rfl
  have hSum : (∑ i, x i • B i) = x := by
    simpa only [B, Pi.basisFun_repr] using B.sum_repr x
  change c v = ev (∑ i, b i • a i)
  rw [← hψ, ← hSum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_comm]

/-- For odd `p`, a nonzero cup product forces the relation from the faithful trace to be
nonzero. -/
theorem classTwoRelation_ne_zero_of_exists_cup [LocallyCompactSpace G]
    (hp : 2 < p) (r : G →ₜ* V) (hr : Function.Surjective r)
    (hKer : r.toMonoidHom.ker = closedPowerCommutator p G)
    (tr : continuousCohomologyZModPLifted p G 2 →ₗ[R] R) (htr : Function.Injective tr)
    (hCup : ∃ a b : H, continuousH1CupClassLifted a b ≠ 0) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    (Sum.elim (fun i => tr (modPBockstein p (a i)))
      (fun t : P => tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2))) : W) ≠ 0 := by
  intro a hZero
  have hOrder (i j : Fin d) (hij : i < j) :
      continuousH1CupClassLifted (a i) (a j) = 0 := by
    have hz := congrFun hZero (Sum.inr ⟨(i, j), hij⟩)
    apply htr
    exact hz.trans (map_zero tr).symm
  have hTwo : (2 : R) ≠ 0 := fun h =>
    (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff R p 2).mp h))
  have hAll (i j : Fin d) : continuousH1CupClassLifted (a i) (a j) = 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hOrder i j h
    · have he := continuousH1CupClassLifted_eq_neg_swap (a i) (a i)
      have hz := eq_neg_iff_add_eq_zero.mp he
      rw [← two_smul R] at hz
      exact (smul_eq_zero.mp hz).resolve_left hTwo
    · rw [continuousH1CupClassLifted_eq_neg_swap (a i) (a j), hOrder j i h, neg_zero]
  obtain ⟨c, e, hce⟩ := hCup
  obtain ⟨b, hb⟩ := exists_coordinateCharacter_expansion r hr hKer c
  obtain ⟨v, hv⟩ := exists_coordinateCharacter_expansion r hr hKer e
  apply hce
  let cup := continuousH1CupProductLifted (p := p) (G := G)
  change cup c e = 0
  rw [hb, hv, map_sum]
  simp only [a] at hAll
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    cup, continuousH1CupProductLifted_apply, hAll, smul_zero, Finset.sum_const_zero]

end

end JannsenWingberg
