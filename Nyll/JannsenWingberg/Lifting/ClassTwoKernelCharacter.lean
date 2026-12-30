/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ClassTwoCocycleDescent
public import Mathlib.GroupTheory.OrderOfElement

/-! # Characters detecting the actual second lower central layer -/

public section

noncomputable section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP LowerQCentral
open ClassFieldTower.ProP.FreeProPH2Cocycle
open scoped BigOperators commutatorElement

variable {p d : ℕ}
local notation "V" => Multiplicative (Fin d → ZMod p)
local notation "R" => Multiplicative (ZMod p)

private theorem standard_lift_factorization (z : trivialZModPCocyclesLifted p V 2)
    (x : H2CocycleExtension z) :
    x = (⟨x.left, 1⟩ : H2CocycleExtension z) * ⟨0, x.right⟩ := by
  apply H2CocycleExtension.ext
  · change x.left = x.left + 0 + normalizedCocycle z 1 x.right
    rw [normalizedCocycle_one_left, add_zero, add_zero]
  · exact (one_mul x.right).symm

private theorem testExtension_pow_eq_standard_lift (z : trivialZModPCocyclesLifted p V 2)
    (x : H2CocycleExtension z) : x ^ p = (⟨0, x.right⟩ : H2CocycleExtension z) ^ p := by
  let q := H2CocycleExtension.projection z
  let k : q.toMonoidHom.ker := ⟨⟨x.left, 1⟩, rfl⟩
  let s : H2CocycleExtension z := ⟨0, x.right⟩
  have hPow : k ^ p = 1 := classTwoCocycleKernel_pow z k
  have hComm : Commute k.val s :=
    (Subgroup.mem_center_iff.mp (H2CocycleExtension.kernel_le_center z k.property) s).symm
  calc
    x ^ p = (k.val * s) ^ p := congrArg (· ^ p) (standard_lift_factorization z x)
    _ = k.val ^ p * s ^ p := hComm.mul_pow p
    _ = _ := by
      rw [show k.val ^ p = 1 from congrArg Subtype.val hPow, one_mul]

private theorem commutator_mul_center_left {X : Type*} [Group X] {k : X}
    (hk : k ∈ Subgroup.center X) (x y : X) : ⁅k * x, y⁆ = ⁅x, y⁆ := by
  have h := Subgroup.mem_center_iff.mp hk
  rw [commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_eq_one_iff_mul_comm.mpr (h y).symm, mul_one,
    (h ⁅x, y⁆).symm, mul_inv_cancel_right]

private theorem commutator_mul_center_right {X : Type*} [Group X] {k : X}
    (hk : k ∈ Subgroup.center X) (x y : X) : ⁅x, k * y⁆ = ⁅x, y⁆ := by
  rw [← commutatorElement_inv (k * y) x, commutator_mul_center_left hk,
    commutatorElement_inv]

private theorem testExtension_commutator_eq_standard_lifts (z : trivialZModPCocyclesLifted p V 2)
    (x y : H2CocycleExtension z) : ⁅x, y⁆ =
      ⁅(⟨0, x.right⟩ : H2CocycleExtension z), (⟨0, y.right⟩ : H2CocycleExtension z)⁆ := by
  let E := H2CocycleExtension z
  let q := H2CocycleExtension.projection z
  let kx : E := ⟨x.left, 1⟩
  let ky : E := ⟨y.left, 1⟩
  let sx : E := ⟨0, x.right⟩
  let sy : E := ⟨0, y.right⟩
  have hx : kx ∈ Subgroup.center E :=
    H2CocycleExtension.kernel_le_center z (show kx ∈ q.ker from rfl)
  have hy : ky ∈ Subgroup.center E :=
    H2CocycleExtension.kernel_le_center z (show ky ∈ q.ker from rfl)
  calc
    _ = ⁅kx * sx, ky * sy⁆ := congrArg₂ (fun a b : E => ⁅a, b⁆)
      (standard_lift_factorization z x) (standard_lift_factorization z y)
    _ = _ := by rw [commutator_mul_center_left hx, commutator_mul_center_right hy]

private theorem exists_kernelCharacter_of_classTwoCocycleLift
    {E : Type} [Group E] [TopologicalSpace E]
    (q : E →ₜ* V) (z : trivialZModPCocyclesLifted p V 2)
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p)
    (hPower : ∀ i, (⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension z) ^ p =
      ⟨ULift.up (b i), 1⟩)
    (hBracket : ∀ i j, i < j →
      ⁅(⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension z),
        (⟨0, finiteClassTwoBasis j⟩ : H2CocycleExtension z)⁆ = ⟨ULift.up (c i j), 1⟩)
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i)
    (f : E →ₜ* H2CocycleExtension z)
    (hf : (H2CocycleExtension.projection z).comp f = q) :
    ∃ χ : q.toMonoidHom.ker →* R,
      (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i) ∧
      ∀ i j, i < j → ∀ x : q.toMonoidHom.ker, x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j := by
  let q₀ := H2CocycleExtension.projection z
  let h (x : E) : q₀ (f x) = q x := DFunLike.congr_fun hf x
  let f₀ : q.toMonoidHom.ker →* q₀.toMonoidHom.ker :=
    (f.toMonoidHom.comp q.toMonoidHom.ker.subtype).codRestrict _ (by
      intro x
      exact MonoidHom.mem_ker.mpr ((h x.val).trans (MonoidHom.mem_ker.mp x.property)))
  let down : FreeProPH2Cocycle.A p →+ ZMod p :=
    { toFun := ULift.down
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let χ : q.toMonoidHom.ker →* R := down.toMultiplicative.comp
    ((H2CocycleExtension.kernelMulEquiv z).toMonoidHom.comp f₀)
  have hBasis (i : Fin d) : (f (y i)).right = finiteClassTwoBasis i := (h (y i)).trans (hy i)
  refine ⟨χ, ?_, ?_⟩
  · intro i x hx
    change (f x.val).left.down = b i
    rw [hx, map_pow, testExtension_pow_eq_standard_lift, hBasis,
      hPower]
  · intro i j hij x hx
    change (f x.val).left.down = c i j
    change (f.toMonoidHom x.val).left.down = _
    rw [hx, map_commutatorElement]
    change ⁅f (y i), f (y j)⁆.left.down = _
    rw [testExtension_commutator_eq_standard_lifts,
      hBasis, hBasis, hBracket i j hij]

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

/-- The actual positive-exponent scalar lift gives a character of the same marked kernel
with its prescribed Qth-power and ordered commutator values. -/
theorem exists_kernelCharacter_of_integralFiniteClassTwoCocycleLift
    (Q : ℕ+) {E : Type} [Group E] [TopologicalSpace E]
    (q : E →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i)
    (f : E →ₜ* H2CocycleExtension (integralFiniteClassTwoCocycle Q b c))
    (hf : (H2CocycleExtension.projection (integralFiniteClassTwoCocycle Q b c)).comp f = q) :
    ∃ χ : q.toMonoidHom.ker →* Multiplicative (ZMod (Q : ℕ)),
      (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ (Q : ℕ) → (χ x).toAdd = b i) ∧
      ∀ i j, i < j → ∀ x : q.toMonoidHom.ker,
        x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j :=
  exists_kernelCharacter_of_classTwoCocycleLift q (integralFiniteClassTwoCocycle Q b c) b c
    (integralFiniteClassTwoCocycle_basis_power Q b c)
    (fun _ _ hij => integralFiniteClassTwoCocycle_basis_commutator Q b c hij) y hy f hf

/-- Vanishing of the integral weighted class constructs a character on the original
second closed lower Q-central kernel, retaining the prescribed first quotient map. -/
theorem exists_classTwoKernelCharacter_of_integral_cup_bockstein_zero
    (Q : ℕ+)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) :
    let a (i : Fin d) :=
      continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    let N := (term (G := G) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : G ⧸ N →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ))) (_hq : q.comp j = r)
      (y : Fin d → G ⧸ N), (∀ i, q (y i) = finiteClassTwoBasis i) →
      ((∑ i, (b i).val • integralBockstein Q (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 →
      ∃ χ : q.toMonoidHom.ker →* Multiplicative (ZMod (Q : ℕ)),
        (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ (Q : ℕ) → (χ x).toAdd = b i) ∧
        ∀ i j, i < j → ∀ x : q.toMonoidHom.ker,
          x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j := by
  intro a w N inst j q hq y hy hZero
  obtain ⟨f, hf⟩ := exists_descended_integralFiniteClassTwoCocycleLift Q r b c hZero
  have hQ :
      (H2CocycleExtension.projection (integralFiniteClassTwoCocycle Q b c)).comp f = q := by
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact (DFunLike.congr_fun hf x).trans (DFunLike.congr_fun hq x).symm
  exact exists_kernelCharacter_of_integralFiniteClassTwoCocycleLift Q q b c y hy f hQ

variable [Fact p.Prime]

/-- A lift into the original prime scalar extension gives its prescribed kernel character
by the same coefficient projection used for the integral extension. -/
theorem exists_kernelCharacter_of_finiteClassTwoCocycleLift
    {E : Type} [Group E] [TopologicalSpace E]
    (q : E →ₜ* V) (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p)
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i)
    (f : E →ₜ* H2CocycleExtension (finiteClassTwoCocycle b c))
    (hf : (H2CocycleExtension.projection (finiteClassTwoCocycle b c)).comp f = q) :
    ∃ χ : q.toMonoidHom.ker →* R,
      (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i) ∧
      ∀ i j, i < j → ∀ x : q.toMonoidHom.ker, x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j :=
  exists_kernelCharacter_of_classTwoCocycleLift q (finiteClassTwoCocycle b c) b c
    (finiteClassTwoCocycle_basis_power b c)
    (fun _ _ hij => finiteClassTwoCocycle_basis_commutator b c hij) y hy f hf

/-- Vanishing of the actual weighted class gives an ordered-coordinate kernel character
on the second closed lower `p`-central quotient. -/
theorem exists_classTwoKernelCharacter_of_cup_bockstein_zero
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (r : G →ₜ* V) (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    let N := (term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : G ⧸ N →ₜ* V) (_hq : q.comp j = r) (y : Fin d → G ⧸ N),
      (∀ i, q (y i) = finiteClassTwoBasis i) →
      ((∑ i, (b i).val • modPBockstein p (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 →
      ∃ χ : q.toMonoidHom.ker →* R,
        (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i) ∧
        ∀ i j, i < j → ∀ x : q.toMonoidHom.ker, x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j := by
  intro a w N inst j q hq y hy hZero
  obtain ⟨f, hf⟩ := exists_descended_finiteClassTwoCocycleLift r b c hZero
  have hQ : (H2CocycleExtension.projection (finiteClassTwoCocycle b c)).comp f = q := by
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact (DFunLike.congr_fun hf x).trans (DFunLike.congr_fun hq x).symm
  exact exists_kernelCharacter_of_finiteClassTwoCocycleLift q b c y hy f hQ

end JannsenWingberg
