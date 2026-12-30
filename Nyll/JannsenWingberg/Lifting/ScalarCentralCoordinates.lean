/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionSplitting
public import Nyll.JannsenWingberg.Cohomology.HeisenbergCup
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralCupAlternating
public import Nyll.JannsenWingberg.Cohomology.IntegralCocycleSplitting

/-! # Scalar coordinates of a finite central lifting obstruction -/

public section

noncomputable section

namespace JannsenWingberg

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open scoped Topology BigOperators

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

universe u

variable {p : ℕ}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
variable {E V : Type u} [Group E] [TopologicalSpace E] [DiscreteTopology E]
  [Group V] [TopologicalSpace V] [DiscreteTopology V]

/-- A lift through a scalar central extension exists precisely when its normalized
section factor, pulled back to the source, represents zero in continuous degree two. -/
theorem exists_lift_iff_zero_of_normalized_factor
    (q : E →ₜ* V) (r : G →ₜ* V) (ι : Multiplicative (ZMod p) →* E)
    (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E) (s : V → E) (hs : ∀ v, q (s v) = v)
    (z : trivialZModPCocyclesLifted p G 2)
    (hFactor : ∀ g h : G, s (r g) * s (r h) =
      ι (Multiplicative.ofAdd (normalizedCocycle z g h).down) * s (r (g * h))) :
    (∃ f : G →ₜ* E, q.comp f = r) ↔
      ContinuousCohomology.π (trivialZModPLifted p G) 2 z = 0 := by
  let C := H2CocycleExtension z
  let value (x : C) : E := ι (Multiplicative.ofAdd x.left.down) * s (r x.right)
  have hMul (x y : C) : value (x * y) = value x * value y := by
    let a := ι (Multiplicative.ofAdd x.left.down)
    let b := ι (Multiplicative.ofAdd y.left.down)
    let c := ι (Multiplicative.ofAdd (normalizedCocycle z x.right y.right).down)
    have hComm : s (r x.right) * b = b * s (r x.right) :=
      Subgroup.mem_center_iff.mp (hCentral ⟨_, rfl⟩) (s (r x.right))
    calc
      value (x * y) = (a * b * c) * s (r (x.right * y.right)) := by
        change ι (Multiplicative.ofAdd
          (x.left.down + y.left.down + (normalizedCocycle z x.right y.right).down)) *
            s (r (x.right * y.right)) = _
        rw [ofAdd_add, ofAdd_add, map_mul, map_mul]
      _ = (a * b) * (s (r x.right) * s (r y.right)) := by
        rw [hFactor x.right y.right, mul_assoc]
      _ = value x * value y := by
        change (a * b) * (s (r x.right) * s (r y.right)) =
          (a * s (r x.right)) * (b * s (r y.right))
        simpa only [mul_assoc] using congrArg (fun c => a * c * s (r y.right)) hComm.symm
  let F : C →ₜ* E :=
    { toMonoidHom := MonoidHom.mk' value hMul
      continuous_toFun := by
        have hLeft : Continuous (fun x : C => x.left) :=
          continuous_fst.comp (H2CocycleExtension.toProdHomeomorph z).continuous
        have hRight : Continuous (fun x : C => x.right) :=
          continuous_snd.comp (H2CocycleExtension.toProdHomeomorph z).continuous
        have hi : Continuous (fun a : ZMod p => ι (Multiplicative.ofAdd a)) :=
          continuous_of_discreteTopology
        exact (hi.comp (continuous_uliftDown.comp hLeft)).mul
          ((continuous_of_discreteTopology (f := s)).comp (r.continuous_toFun.comp hRight)) }
  have hBase (x : C) : q (F x) = r x.right := by
    have hk : ι (Multiplicative.ofAdd x.left.down) ∈ q.toMonoidHom.ker := hRange ▸ ⟨_, rfl⟩
    change q (ι (Multiplicative.ofAdd x.left.down) * s (r x.right)) = r x.right
    rw [map_mul, show q (ι (Multiplicative.ofAdd x.left.down)) = 1 from MonoidHom.mem_ker.mp hk,
      hs, one_mul]
  have hFInj {x y : C} (hright : x.right = y.right) (hF : F x = F y) : x = y := by
    refine H2CocycleExtension.ext z ?_ hright
    apply ULift.ext
    apply Multiplicative.ofAdd.injective
    apply hι
    change ι (Multiplicative.ofAdd x.left.down) * s (r x.right) =
      ι (Multiplicative.ofAdd y.left.down) * s (r y.right) at hF
    rw [hright] at hF
    exact mul_right_cancel hF
  rw [← exists_integralCocycleSection_iff_class_eq_zero z]
  constructor
  · rintro ⟨f, hf⟩
    have hf' (g : G) : q (f g) = r g := DFunLike.congr_fun hf g
    let k (g : G) : E := f g * (s (r g))⁻¹
    have hk (g : G) : k g ∈ ι.range := by
      rw [hRange]
      apply MonoidHom.mem_ker.mpr
      change q (f g * (s (r g))⁻¹) = 1
      rw [map_mul, map_inv, hf', hs, mul_inv_cancel]
    let e := MonoidHom.ofInjective hι
    let b (g : G) : ZMod p := (e.symm ⟨k g, hk g⟩).toAdd
    let σ (g : G) : C := ⟨ULift.up (b g), g⟩
    have hWrite (g : G) : F (σ g) = f g := by
      have hValue : ι (e.symm ⟨k g, hk g⟩) = k g :=
        MonoidHom.apply_ofInjective_symm hι ⟨k g, hk g⟩
      change ι (e.symm ⟨k g, hk g⟩) * s (r g) = f g
      rw [hValue]
      exact inv_mul_cancel_right (f g) (s (r g))
    have hσmul (g h : G) : σ (g * h) = σ g * σ h := by
      apply hFInj (x := σ (g * h)) (y := σ g * σ h) rfl
      rw [map_mul, hWrite, hWrite, hWrite, map_mul]
    have hσ : Continuous σ := by
      rw [continuous_induced_rng]
      have hkCont : Continuous k := f.continuous_toFun.mul
        ((continuous_of_discreteTopology (f := s)).comp r.continuous_toFun).inv
      have hcoeff : Continuous (fun x : ι.range => (e.symm x).toAdd) :=
        continuous_of_discreteTopology
      exact (continuous_uliftUp.comp (hcoeff.comp (hkCont.subtype_mk hk))).prodMk continuous_id
    exact ⟨⟨MonoidHom.mk' σ hσmul, hσ⟩, rfl⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨F.comp σ, ContinuousMonoidHom.ext fun g => ?_⟩
    have hRight : (σ g).right = g := DFunLike.congr_fun hσ g
    exact (hBase (σ g)).trans (congrArg r hRight)

omit [LocallyCompactSpace G] in
private def normalizedEval (g h : G) : trivialZModPCocyclesLifted p G 2 →+ ZMod p where
  toFun z := (normalizedCocycle z g h).down
  map_zero' := by
    unfold FreeProPH2Cocycle.normalizedCocycle
      TopRep.TrivialDegreeTwoCocycles.normalizedCocycle TopRep.TrivialDegreeTwoCocycles.cocycleValue
    rw [map_zero]
    change ((0 : ULift.{u} (ZMod p)) - 0).down = 0
    rw [sub_zero]
    rfl
  map_add' z w := by
    unfold FreeProPH2Cocycle.normalizedCocycle
      TopRep.TrivialDegreeTwoCocycles.normalizedCocycle TopRep.TrivialDegreeTwoCocycles.cocycleValue
    rw [map_add]
    let K := trivialZModPCochainsLifted p G
    let a := K.iCycles 2 z
    let b := K.iCycles 2 w
    change (a.val 1 g (g * h)).down + (b.val 1 g (g * h)).down -
        ((a.val 1 1 1).down + (b.val 1 1 1).down) =
      ((a.val 1 g (g * h)).down - (a.val 1 1 1).down) +
        ((b.val 1 g (g * h)).down - (b.val 1 1 1).down)
    abel

omit [LocallyCompactSpace G] in
private theorem normalizedEval_apply (g h : G) (z : trivialZModPCocyclesLifted p G 2) :
    normalizedEval g h z = (normalizedCocycle z g h).down := rfl

variable [Fact p.Prime]

section CupBockstein

variable {I J : Type*} [Fintype I] [Fintype J]
variable (a : I → ContinuousH1ZMod (p := p) (G := G))
variable (b c : J → ContinuousH1ZMod (p := p) (G := G)) (m : I → ZMod p) (n : J → ZMod p)

/-- The continuous degree-two cocycle with the specified carry and cup coordinates. -/
def cupBocksteinCocycle : trivialZModPCocyclesLifted p G 2 :=
  (∑ i, (m i).val • modPBocksteinCocycle p (a i)) +
    ∑ j, (n j).val • continuousH1CupHomogeneousTwoCocycleLifted (b j) (c j)

omit [LocallyCompactSpace G] in
/-- Normalization evaluates the weighted cocycle as the actual carry and coordinate products. -/
theorem normalizedCocycle_cupBocksteinCocycle (g h : G) :
    (normalizedCocycle (cupBocksteinCocycle a b c m n) g h).down =
      (∑ i, m i * modPSquareCarry p (a i (Additive.ofMul g)) (a i (Additive.ofMul h))) +
        ∑ j, n j * (b j (Additive.ofMul g) * c j (Additive.ofMul h)) := by
  rw [← normalizedEval_apply, cupBocksteinCocycle]
  simp only [map_add, map_sum, map_nsmul, normalizedEval_apply,
    normalizedCocycle_modPBocksteinCocycle, normalizedCocycle_cup_down,
    nsmul_eq_mul, ZMod.natCast_zmod_val]

omit [LocallyCompactSpace G] in
/-- The cohomology class of the weighted cocycle is the corresponding weighted class sum. -/
theorem classOf_cupBocksteinCocycle :
    ContinuousCohomology.π (trivialZModPLifted p G) 2 (cupBocksteinCocycle a b c m n) =
      (∑ i, (m i).val • modPBockstein p (a i)) +
        ∑ j, (n j).val • continuousH1CupClassLifted (b j) (c j) := by
  rw [cupBocksteinCocycle, map_add, map_sum, map_sum]
  simp only [map_nsmul]
  rfl

end CupBockstein

/-- A scalar lift exists exactly when the Bockstein and cup sum given by its section factor
vanishes. The index sets allow all power and ordered commutator terms of a finite basis. -/
theorem exists_lift_iff_cup_bockstein_eq_zero_of_factor
    {I J : Type*} [Fintype I] [Fintype J]
    (q : E →ₜ* V) (r : G →ₜ* V) (ι : Multiplicative (ZMod p) →* E)
    (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E) (s : V → E) (hs : ∀ v, q (s v) = v)
    (a : I → ContinuousH1ZMod (p := p) (G := G))
    (b c : J → ContinuousH1ZMod (p := p) (G := G)) (m : I → ZMod p) (n : J → ZMod p)
    (hFactor : ∀ g h : G, s (r g) * s (r h) = ι (Multiplicative.ofAdd
      ((∑ i, m i * modPSquareCarry p (a i (Additive.ofMul g)) (a i (Additive.ofMul h))) +
        ∑ j, n j * (b j (Additive.ofMul g) * c j (Additive.ofMul h)))) * s (r (g * h))) :
    (∃ f : G →ₜ* E, q.comp f = r) ↔
      ((∑ i, (m i).val • modPBockstein p (a i)) +
        ∑ j, (n j).val • continuousH1CupClassLifted (b j) (c j)) = 0 := by
  rw [exists_lift_iff_zero_of_normalized_factor q r ι hι hRange hCentral s hs
    (cupBocksteinCocycle a b c m n) (fun g h =>
      (normalizedCocycle_cupBocksteinCocycle a b c m n g h).symm ▸ hFactor g h),
    classOf_cupBocksteinCocycle]

/-- A comparison preserving the Bockstein and cup coordinates of a given central factor
transports a scalar lifting problem. Both maps to the finite quotient use the same section. -/
theorem exists_lift_of_preserves_cup_bockstein_coordinates
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    {I J : Type*} [Fintype I] [Fintype J]
    (q : E →ₜ* V) (r : G →ₜ* V) (r' : H →ₜ* V) (ι : Multiplicative (ZMod p) →* E)
    (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E) (s : V → E) (hs : ∀ v, q (s v) = v)
    (a : I → ContinuousH1ZMod (p := p) (G := V))
    (b c : J → ContinuousH1ZMod (p := p) (G := V)) (m : I → ZMod p) (n : J → ZMod p)
    (hFactor : ∀ x y : V, s x * s y = ι (Multiplicative.ofAdd
      ((∑ i, m i * modPSquareCarry p (a i (Additive.ofMul x)) (a i (Additive.ofMul y))) +
        ∑ j, n j * (b j (Additive.ofMul x) * c j (Additive.ofMul y)))) * s (x * y))
    (compare : continuousCohomologyZModPLifted p G 2 →+ continuousCohomologyZModPLifted p H 2)
    (hBockstein : ∀ i,
      compare (modPBockstein p (continuousH1ZModRestriction (p := p) r (a i))) =
        modPBockstein p (continuousH1ZModRestriction (p := p) r' (a i)))
    (hCup : ∀ j, compare (continuousH1CupClassLifted
        (continuousH1ZModRestriction (p := p) r (b j))
        (continuousH1ZModRestriction (p := p) r (c j))) =
      continuousH1CupClassLifted
        (continuousH1ZModRestriction (p := p) r' (b j))
        (continuousH1ZModRestriction (p := p) r' (c j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  have hSource := exists_lift_iff_cup_bockstein_eq_zero_of_factor q r ι hι hRange hCentral s hs
    (fun i => continuousH1ZModRestriction (p := p) r (a i))
    (fun j => continuousH1ZModRestriction (p := p) r (b j))
    (fun j => continuousH1ZModRestriction (p := p) r (c j)) m n (by
      intro g h
      rw [map_mul r]
      simpa only [continuousH1ZModRestriction_apply, toMul_ofMul] using
        hFactor (r g) (r h))
  have hTarget := exists_lift_iff_cup_bockstein_eq_zero_of_factor q r' ι hι hRange hCentral s hs
    (fun i => continuousH1ZModRestriction (p := p) r' (a i))
    (fun j => continuousH1ZModRestriction (p := p) r' (b j))
    (fun j => continuousH1ZModRestriction (p := p) r' (c j)) m n (by
      intro g h
      rw [map_mul r']
      simpa only [continuousH1ZModRestriction_apply, toMul_ofMul] using
        hFactor (r' g) (r' h))
  apply hTarget.mpr
  have hZero := congrArg compare (hSource.mp hLift)
  simpa only [map_add, map_sum, map_nsmul, map_zero, hBockstein, hCup] using hZero

section IntegralCoordinates

variable (Q : ℕ+)

variable {I J : Type*} [Fintype I] [Fintype J]
variable (a : I → ContinuousH1ZMod (p := (Q : ℕ)) (G := G))
variable (b c : J → ContinuousH1ZMod (p := (Q : ℕ)) (G := G))
variable (m : I → ZMod (Q : ℕ)) (n : J → ZMod (Q : ℕ))

/-- The actual cyclic-square Bockstein and cup cocycles with prescribed finite
power and commutator coefficients, at every positive exponent. -/
noncomputable def integralCupBocksteinCocycle : trivialZModPCocyclesLifted (Q : ℕ) G 2 :=
  (∑ i, (m i).val • integralBocksteinCocycle Q (a i)) +
    ∑ j, (n j).val • continuousH1CupHomogeneousTwoCocycleLifted (b j) (c j)

omit [LocallyCompactSpace G] in
/-- Normalizing the integral coordinate cocycle gives the original carries
and products of character values. -/
theorem normalizedCocycle_integralCupBocksteinCocycle (g h : G) :
    (normalizedCocycle (integralCupBocksteinCocycle Q a b c m n) g h).down =
      (∑ i, m i * integralSquareCarry Q (a i (Additive.ofMul g)) (a i (Additive.ofMul h))) +
        ∑ j, n j * (b j (Additive.ofMul g) * c j (Additive.ofMul h)) := by
  rw [← normalizedEval_apply, integralCupBocksteinCocycle]
  simp only [map_add, map_sum, map_nsmul, normalizedEval_apply,
    normalizedCocycle_integralBocksteinCocycle, integralNormalizedCocycle_cup_down,
    nsmul_eq_mul, ZMod.natCast_zmod_val]

omit [LocallyCompactSpace G] in
/-- The integral coordinate cocycle represents the same weighted sum of
ordinary Bocksteins and actual continuous cup classes. -/
theorem classOf_integralCupBocksteinCocycle :
    ContinuousCohomology.π (trivialZModPLifted (Q : ℕ) G) 2
      (integralCupBocksteinCocycle Q a b c m n) =
      (∑ i, (m i).val • integralBockstein Q (a i)) +
        ∑ j, (n j).val • continuousH1CupClassLifted (b j) (c j) := by
  rw [integralCupBocksteinCocycle, map_add, map_sum, map_sum]
  simp only [map_nsmul]
  rfl

/-- A scalar central lift at exponent Q exists exactly when its actual
power and commutator obstruction vanishes. No primality of Q is required. -/
theorem exists_lift_iff_integral_cup_bockstein_eq_zero_of_factor
    (qE : E →ₜ* V) (r : G →ₜ* V) (ι : Multiplicative (ZMod (Q : ℕ)) →* E)
    (hι : Function.Injective ι) (hRange : ι.range = qE.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E) (s : V → E) (hs : ∀ v, qE (s v) = v)
    (hFactor : ∀ g h : G, s (r g) * s (r h) = ι (Multiplicative.ofAdd
      ((∑ i, m i * integralSquareCarry Q (a i (Additive.ofMul g)) (a i (Additive.ofMul h))) +
        ∑ j, n j * (b j (Additive.ofMul g) * c j (Additive.ofMul h)))) * s (r (g * h))) :
    (∃ f : G →ₜ* E, qE.comp f = r) ↔
      ((∑ i, (m i).val • integralBockstein Q (a i)) +
        ∑ j, (n j).val • continuousH1CupClassLifted (b j) (c j)) = 0 := by
  rw [exists_lift_iff_zero_of_normalized_factor qE r ι hι hRange hCentral s hs
    (integralCupBocksteinCocycle Q a b c m n) (fun g h =>
      (normalizedCocycle_integralCupBocksteinCocycle Q a b c m n g h).symm ▸ hFactor g h),
    classOf_integralCupBocksteinCocycle]

end IntegralCoordinates

/-- Preserving the integral Bockstein and cup coordinates transports a
scalar central lifting problem while retaining the prescribed first map.
The source and target use one and the same extension and section. -/
theorem exists_lift_of_preserves_integral_cup_bockstein_coordinates
    (Q : ℕ+)
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    {I J : Type*} [Fintype I] [Fintype J]
    (q : E →ₜ* V) (r : G →ₜ* V) (r' : H →ₜ* V) (ι : Multiplicative (ZMod (Q : ℕ)) →* E)
    (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E) (s : V → E) (hs : ∀ v, q (s v) = v)
    (a : I → ContinuousH1ZMod (p := (Q : ℕ)) (G := V))
    (b c : J → ContinuousH1ZMod (p := (Q : ℕ)) (G := V))
    (m : I → ZMod (Q : ℕ)) (n : J → ZMod (Q : ℕ))
    (hFactor : ∀ x y : V, s x * s y = ι (Multiplicative.ofAdd
      ((∑ i, m i * integralSquareCarry Q (a i (Additive.ofMul x)) (a i (Additive.ofMul y))) +
        ∑ j, n j * (b j (Additive.ofMul x) * c j (Additive.ofMul y)))) * s (x * y))
    (compare : continuousCohomologyZModPLifted (Q : ℕ) G 2 →+
      continuousCohomologyZModPLifted (Q : ℕ) H 2)
    (hBockstein : ∀ i,
      compare (integralBockstein Q (continuousH1ZModRestriction (p := (Q : ℕ)) r (a i))) =
        integralBockstein Q (continuousH1ZModRestriction (p := (Q : ℕ)) r' (a i)))
    (hCup : ∀ j, compare (continuousH1CupClassLifted
        (continuousH1ZModRestriction (p := (Q : ℕ)) r (b j))
        (continuousH1ZModRestriction (p := (Q : ℕ)) r (c j))) =
      continuousH1CupClassLifted
        (continuousH1ZModRestriction (p := (Q : ℕ)) r' (b j))
        (continuousH1ZModRestriction (p := (Q : ℕ)) r' (c j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  have hSource := exists_lift_iff_integral_cup_bockstein_eq_zero_of_factor Q
    (fun i => continuousH1ZModRestriction (p := (Q : ℕ)) r (a i))
    (fun j => continuousH1ZModRestriction (p := (Q : ℕ)) r (b j))
    (fun j => continuousH1ZModRestriction (p := (Q : ℕ)) r (c j)) m n
    q r ι hι hRange hCentral s hs (by
      intro g h
      rw [map_mul r]
      simpa only [continuousH1ZModRestriction_apply, toMul_ofMul] using hFactor (r g) (r h))
  have hTarget := exists_lift_iff_integral_cup_bockstein_eq_zero_of_factor Q
    (fun i => continuousH1ZModRestriction (p := (Q : ℕ)) r' (a i))
    (fun j => continuousH1ZModRestriction (p := (Q : ℕ)) r' (b j))
    (fun j => continuousH1ZModRestriction (p := (Q : ℕ)) r' (c j)) m n
    q r' ι hι hRange hCentral s hs (by
      intro g h
      rw [map_mul r']
      simpa only [continuousH1ZModRestriction_apply, toMul_ofMul] using hFactor (r' g) (r' h))
  apply hTarget.mpr
  have hZero := congrArg compare (hSource.mp hLift)
  simpa only [map_add, map_sum, map_nsmul, map_zero, hBockstein, hCup] using hZero

end JannsenWingberg
