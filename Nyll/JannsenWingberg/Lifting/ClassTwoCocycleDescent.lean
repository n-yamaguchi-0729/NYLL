/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.JannsenWingberg.Lifting.ClassTwoCocycleCoordinates
public import Nyll.JannsenWingberg.Lifting.LowerQCentral

/-! # Lifting into the class-two scalar extension from the second closed layer -/

public section

noncomputable section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP LowerQCentral
open ClassFieldTower.ProP.FreeProPH2Cocycle
open scoped BigOperators commutatorElement

variable {p d : ℕ}
local notation "V" => Multiplicative (Fin d → ZMod p)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def testCoefficient (z : trivialZModPCocyclesLifted p V 2) :
    Multiplicative (ZMod p) →* H2CocycleExtension z where
  toFun a := ⟨ULift.up a.toAdd, 1⟩
  map_one' := rfl
  map_mul' a b := by
    apply H2CocycleExtension.ext
    · change ULift.up (a.toAdd + b.toAdd) =
        ULift.up a.toAdd + ULift.up b.toAdd + normalizedCocycle z 1 1
      rw [normalizedCocycle_one_left, add_zero]
      rfl
    · exact (one_mul _).symm

private theorem testCoefficient_range (z : trivialZModPCocyclesLifted p V 2) :
    (testCoefficient z).range = (H2CocycleExtension.projection z).toMonoidHom.ker := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact rfl
  · intro hx
    refine ⟨Multiplicative.ofAdd x.left.down, H2CocycleExtension.ext z rfl ?_⟩
    exact (MonoidHom.mem_ker.mp hx).symm

/-- The kernel of the actual scalar cocycle extension is killed by its coefficient modulus. -/
theorem classTwoCocycleKernel_pow (z : trivialZModPCocyclesLifted p V 2)
    (a : (H2CocycleExtension.projection z).toMonoidHom.ker) : a ^ p = 1 := by
  let e := H2CocycleExtension.kernelMulEquiv z
  apply e.injective
  rw [map_pow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  apply ULift.ext
  change p • (e a).toAdd.down = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Every continuous map into a scalar test extension kills the second closed term of the
lower `p`-central series. This is the term indexed by `2`, starting from `0`. -/
theorem lowerQCentral_second_closure_le_ker_of_classTwoCocycleHom
    (z : trivialZModPCocyclesLifted p V 2) (f : G →ₜ* H2CocycleExtension z) :
    (term (G := G) p 2).topologicalClosure ≤ f.toMonoidHom.ker := by
  let q := H2CocycleExtension.projection z
  let r := q.toMonoidHom.comp f.toMonoidHom
  have hFirst : term (G := G) p 1 ≤ r.ker := by
    rw [term_succ, term_zero]
    refine sup_le ?_ ?_
    · rw [relativePower_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, _, rfl⟩
      apply MonoidHom.mem_ker.mpr
      rw [map_pow]
      exact finiteCoordinateQuotient_pow (r x)
    · apply Subgroup.commutator_le.mpr
      intro x _ y _
      apply MonoidHom.mem_ker.mpr
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hImage (x : G) (hx : x ∈ term (G := G) p 1) : f x ∈ q.toMonoidHom.ker :=
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (hFirst hx))
  refine Subgroup.topologicalClosure_minimal _ ?_
    (ProCGroups.ContinuousMonoidHom.isClosed_ker f)
  rw [term_succ]
  refine sup_le ?_ ?_
  · rw [relativePower_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change f (x ^ p) = 1
    rw [map_pow]
    exact congrArg Subtype.val (classTwoCocycleKernel_pow z ⟨f x, hImage x hx⟩)
  · apply Subgroup.commutator_le.mpr
    intro x hx y _
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (H2CocycleExtension.kernel_le_center z (hImage x hx)) (f y)).symm

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

private theorem exists_classTwoCocycleLift_iff_class_eq_zero_of_normalized
    [LocallyCompactSpace G] (r : G →ₜ* V)
    (z : trivialZModPCocyclesLifted p V 2) (zG : trivialZModPCocyclesLifted p G 2)
    (hz : ∀ g h : G,
      (normalizedCocycle z (r g) (r h)).down = (normalizedCocycle zG g h).down) :
    (∃ f : G →ₜ* H2CocycleExtension z, (H2CocycleExtension.projection z).comp f = r) ↔
      ContinuousCohomology.π (trivialZModPLifted p G) 2 zG = 0 := by
  let E := H2CocycleExtension z
  let : DiscreteTopology E := (H2CocycleExtension.toProdHomeomorph z).symm.discreteTopology
  let q := H2CocycleExtension.projection z
  let ι := testCoefficient z
  have hι : Function.Injective ι := by
    intro x y h
    apply Multiplicative.toAdd.injective
    exact congrArg (fun a => a.left.down) h
  let s (v : V) : E := ⟨0, v⟩
  have hs (v : V) : q (s v) = v := rfl
  have hRange : ι.range = q.toMonoidHom.ker := testCoefficient_range z
  apply exists_lift_iff_zero_of_normalized_factor q r ι hι hRange
    (hRange ▸ H2CocycleExtension.kernel_le_center z) s hs zG
  intro g h
  apply H2CocycleExtension.ext
  · apply ULift.ext
    change (0 + 0 + normalizedCocycle z (r g) (r h)).down =
      (ULift.up (normalizedCocycle zG g h).down + 0 +
        normalizedCocycle z 1 (r (g * h))).down
    rw [zero_add, zero_add, add_zero, normalizedCocycle_one_left, add_zero]
    exact hz g h
  · change r g * r h = 1 * r (g * h)
    rw [one_mul, map_mul]

private theorem exists_descended_classTwoCocycleLift_of_lift
    (r : G →ₜ* V) (z : trivialZModPCocyclesLifted p V 2)
    (hLift : ∃ f : G →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp f = r) :
    let N := (term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∃ f : G ⧸ N →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp
        (f.comp (ProCGroups.ContinuousMonoidHom.quotientMk N)) = r := by
  intro N inst
  obtain ⟨f, hf⟩ := hLift
  let hker : N ≤ f.toMonoidHom.ker := lowerQCentral_second_closure_le_ker_of_classTwoCocycleHom z f
  let l := ProCGroups.QuotientGroup.liftₜ N f hker
  refine ⟨l, ContinuousMonoidHom.ext fun x => ?_⟩
  change (H2CocycleExtension.projection z) (l (QuotientGroup.mk' N x)) = r x
  rw [show l (QuotientGroup.mk' N x) = f x from ProCGroups.QuotientGroup.liftₜ_apply_mk N f hker x]
  exact DFunLike.congr_fun hf x

/-- At a positive exponent, lifting the prescribed first map into the actual scalar test
extension is equivalent to vanishing of its integral cup and Bockstein class. -/
theorem exists_integralFiniteClassTwoCocycleLift_iff_cup_bockstein_eq_zero
    (Q : ℕ+) [LocallyCompactSpace G]
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) :
    let z := integralFiniteClassTwoCocycle Q b c
    let a (i : Fin d) :=
      continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    (∃ f : G →ₜ* H2CocycleExtension z, (H2CocycleExtension.projection z).comp f = r) ↔
      ((∑ i, (b i).val • integralBockstein Q (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 := by
  intro z a w
  rw [exists_classTwoCocycleLift_iff_class_eq_zero_of_normalized r z
    (integralCupBocksteinCocycle Q a (fun k => a k.2) (fun k => a k.1) b w) (by
      intro g h
      change (normalizedCocycle (integralFiniteClassTwoCocycle Q b c) (r g) (r h)).down =
        (normalizedCocycle
          (integralCupBocksteinCocycle Q a (fun k => a k.2) (fun k => a k.1) b w) g h).down
      rw [normalizedCocycle_integralFiniteClassTwoCocycle,
        normalizedCocycle_integralCupBocksteinCocycle]
      simp only [a, continuousH1ZModRestriction_apply, toMul_ofMul, w]),
    classOf_integralCupBocksteinCocycle]

/-- The same prescribed first map descends to the actual quotient by the second closed
lower Q-central term when its integral scalar obstruction vanishes. -/
theorem exists_descended_integralFiniteClassTwoCocycleLift (Q : ℕ+) [LocallyCompactSpace G]
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) :
    let z := integralFiniteClassTwoCocycle Q b c
    let a (i : Fin d) :=
      continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    let N := (term (G := G) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ((∑ i, (b i).val • integralBockstein Q (a i)) +
      ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 →
    ∃ f : G ⧸ N →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp
        (f.comp (ProCGroups.ContinuousMonoidHom.quotientMk N)) = r := by
  intro z a w N inst hZero
  exact exists_descended_classTwoCocycleLift_of_lift r z
    ((exists_integralFiniteClassTwoCocycleLift_iff_cup_bockstein_eq_zero Q r b c).mpr hZero)

variable [Fact p.Prime]

/-- A continuous lift into the original prime test extension is equivalent to vanishing
of its actual weighted class, using characters restricted along the original marking. -/
theorem exists_finiteClassTwoCocycleLift_iff_cup_bockstein_eq_zero [LocallyCompactSpace G]
    (r : G →ₜ* V) (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) :
    let z := finiteClassTwoCocycle b c
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    (∃ f : G →ₜ* H2CocycleExtension z, (H2CocycleExtension.projection z).comp f = r) ↔
      ((∑ i, (b i).val • modPBockstein p (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 := by
  intro z a w
  rw [exists_classTwoCocycleLift_iff_class_eq_zero_of_normalized r z
    (cupBocksteinCocycle a (fun k => a k.2) (fun k => a k.1) b w) (by
      intro g h
      change (normalizedCocycle (finiteClassTwoCocycle b c) (r g) (r h)).down =
        (normalizedCocycle
          (cupBocksteinCocycle a (fun k => a k.2) (fun k => a k.1) b w) g h).down
      rw [normalizedCocycle_finiteClassTwoCocycle, normalizedCocycle_cupBocksteinCocycle]
      simp only [a, continuousH1ZModRestriction_apply, toMul_ofMul, w]),
    classOf_cupBocksteinCocycle]

/-- A vanishing weighted class gives the original prime lift on the quotient by the second
closed term, using the same quotient construction as the integral lift. -/
theorem exists_descended_finiteClassTwoCocycleLift [LocallyCompactSpace G]
    (r : G →ₜ* V) (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) :
    let z := finiteClassTwoCocycle b c
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    let N := (term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ((∑ i, (b i).val • modPBockstein p (a i)) +
      ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 →
    ∃ f : G ⧸ N →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp
        (f.comp (ProCGroups.ContinuousMonoidHom.quotientMk N)) = r := by
  intro z a w N inst hZero
  exact exists_descended_classTwoCocycleLift_of_lift r z
    ((exists_finiteClassTwoCocycleLift_iff_cup_bockstein_eq_zero r b c).mpr hZero)

end JannsenWingberg
