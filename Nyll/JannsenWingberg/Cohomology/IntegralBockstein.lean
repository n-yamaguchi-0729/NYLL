/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.IntegralSquareCoefficients
public import Nyll.JannsenWingberg.Cohomology.IntegralCocycleSplitting

/-! # The actual continuous Bockstein at every positive cyclic exponent -/

public section

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation Topology
open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u v

variable (n : ℕ+)

local notation "qNat" => (n : ℕ)

section Continuous

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

private def integralBocksteinCochain (a : ContinuousH1ZMod (p := qNat) (G := G)) :
    (trivialZModPCochainsLifted qNat G).X 2 := by
  let d : (ZMod qNat × ZMod qNat) → ULift.{u} (ZMod qNat) :=
    fun t => ULift.up (integralSquareCarry n t.1 t.2)
  let c : C((G × G) × G, ULift.{u} (ZMod qNat)) :=
    ⟨fun t => d (a (Additive.ofMul (t.1.1⁻¹ * t.1.2)), a (Additive.ofMul (t.1.2⁻¹ * t.2))),
      (continuous_of_discreteTopology (f := d)).comp
        ((a.continuous_toFun.comp (by
          change Continuous fun t : (G × G) × G => t.1.1⁻¹ * t.1.2
          fun_prop)).prodMk (a.continuous_toFun.comp (by
          change Continuous fun t : (G × G) × G => t.1.2⁻¹ * t.2
          fun_prop)))⟩
  let f := ContinuousMap.curry (ContinuousMap.curry c)
  refine ⟨f, ?_⟩
  intro g
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  apply ContinuousMap.ext
  intro z
  change d (a (Additive.ofMul ((g⁻¹ * x)⁻¹ * (g⁻¹ * y))),
      a (Additive.ofMul ((g⁻¹ * y)⁻¹ * (g⁻¹ * z)))) =
    d (a (Additive.ofMul (x⁻¹ * y)), a (Additive.ofMul (y⁻¹ * z)))
  rw [show (g⁻¹ * x)⁻¹ * (g⁻¹ * y) = x⁻¹ * y by group,
    show (g⁻¹ * y)⁻¹ * (g⁻¹ * z) = y⁻¹ * z by group]

omit [LocallyCompactSpace G] in
private theorem integralBocksteinCochain_mem_cycles (a : ContinuousH1ZMod (p := qNat) (G := G)) :
    ((trivialZModPCochainsLifted qNat G).d 2 3).hom (integralBocksteinCochain n a) = 0 := by
  change _ = (0 : (TopRep.resolutionX (trivialZModPLifted qNat G) 4).ρ.invariants)
  apply Subtype.ext
  ext x y z w
  have hd := TopRep.homogeneousCochains.d_apply (trivialZModPLifted qNat G) 2
    (integralBocksteinCochain n a)
  rw [congrArg (fun τ => τ x y z w) hd]
  simp only [Nat.reduceAdd, ZeroMemClass.coe_zero, zero_apply]
  apply ULift.ext
  let b (g : G) := a (Additive.ofMul g)
  have hb (g h : G) : b (g * h) = b g + b h :=
    map_add a (Additive.ofMul g) (Additive.ofMul h)
  change integralSquareCarry n (b (y⁻¹ * z)) (b (z⁻¹ * w)) -
      (integralSquareCarry n (b (x⁻¹ * z)) (b (z⁻¹ * w)) -
        (integralSquareCarry n (b (x⁻¹ * y)) (b (y⁻¹ * w)) -
          integralSquareCarry n (b (x⁻¹ * y)) (b (y⁻¹ * z)))) = 0
  rw [← show (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z by group, hb (x⁻¹ * y) (y⁻¹ * z),
    ← show (y⁻¹ * z) * (z⁻¹ * w) = y⁻¹ * w by group, hb (y⁻¹ * z) (z⁻¹ * w)]
  let r := b (x⁻¹ * y)
  let s := b (y⁻¹ * z)
  let t := b (z⁻¹ * w)
  change integralSquareCarry n s t - (integralSquareCarry n (r + s) t -
    (integralSquareCarry n r (s + t) - integralSquareCarry n r s)) = 0
  calc
    _ = (integralSquareCarry n s t + integralSquareCarry n r (s + t)) -
        (integralSquareCarry n r s + integralSquareCarry n (r + s) t) := by abel
    _ = 0 := sub_eq_zero.mpr (integralSquareCarry_cocycle n r s t).symm

/-- The Bockstein representative obtained from the actual cyclic-square coefficient boundary. -/
noncomputable def integralBocksteinCocycle (a : ContinuousH1ZMod (p := qNat) (G := G)) :
    trivialZModPCocyclesLifted qNat G 2 :=
  homogeneousCocycleOfElement (trivialZModPLifted qNat G) 2
    (integralBocksteinCochain n a) (integralBocksteinCochain_mem_cycles n a)

/-- The continuous Z/n class of the cyclic coefficient Bockstein. -/
@[expose]
noncomputable def integralBockstein (a : ContinuousH1ZMod (p := qNat) (G := G)) :
    continuousCohomologyZModPLifted qNat G 2 :=
  ContinuousCohomology.π (trivialZModPLifted qNat G) 2 (integralBocksteinCocycle n a)

omit [LocallyCompactSpace G] in
/-- On consecutive group increments the normalized Bockstein cocycle is the cyclic carry. -/
theorem normalizedCocycle_integralBocksteinCocycle
    (a : ContinuousH1ZMod (p := qNat) (G := G)) (g h : G) :
    (normalizedCocycle (integralBocksteinCocycle n a) g h).down =
      integralSquareCarry n (a (Additive.ofMul g)) (a (Additive.ofMul h)) := by
  change ((((trivialZModPCochainsLifted qNat G).iCycles 2).hom
      (integralBocksteinCocycle n a)).val 1 g (g * h)).down -
    ((((trivialZModPCochainsLifted qNat G).iCycles 2).hom
      (integralBocksteinCocycle n a)).val 1 1 1).down = _
  rw [integralBocksteinCocycle, iCycles_homogeneousCocycleOfElement]
  change integralSquareCarry n (a (Additive.ofMul (1⁻¹ * g))) (a (Additive.ofMul (g⁻¹ * (g * h)))) -
    integralSquareCarry n (a (Additive.ofMul (1⁻¹ * 1 : G))) (a (Additive.ofMul (1⁻¹ * 1 : G))) = _
  simp only [inv_one, one_mul, inv_mul_cancel_left, ofMul_one, map_zero,
    integralSquareCarry_zero, sub_zero]

omit [LocallyCompactSpace G] in
private theorem integralSquareInclusion_normalizedCocycle
    (a : ContinuousH1ZMod (p := qNat) (G := G)) (g h : G) :
    integralSquareInclusion n (normalizedCocycle (integralBocksteinCocycle n a) g h).down =
      ((a (Additive.ofMul g)).val : ZMod (qNat ^ 2)) + (a (Additive.ofMul h)).val -
        (a (Additive.ofMul (g * h))).val := by
  rw [normalizedCocycle_integralBocksteinCocycle, integralSquareInclusion_carry]
  rw [show a (Additive.ofMul (g * h)) = a (Additive.ofMul g) + a (Additive.ofMul h)
    from map_add a _ _]

omit [LocallyCompactSpace G] in
/-- An ambient cyclic-square lift of a reduced character lifts into the Bockstein extension.
On the kernel the Bockstein coordinate recovers the original cyclic-square value. -/
theorem exists_integralBocksteinCocycle_lift {U : Type v} [Group U] [TopologicalSpace U]
    (q : U →ₜ* G) (a : ContinuousH1ZMod (p := qNat) (G := G)) (f : Additive U →ₜ+ ZMod (qNat ^ 2))
    (hf : ∀ x : U, integralSquareReduction n (f (Additive.ofMul x)) = a (Additive.ofMul (q x))) :
    let z := integralBocksteinCocycle n a
    ∃ l : U →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp l = q ∧
      ∀ t : q.toMonoidHom.ker,
        integralSquareInclusion n (l t).left.down = f (Additive.ofMul t.val) := by
  intro z
  let a₀ : C(U, ZMod qNat) :=
    ⟨fun x => a (Additive.ofMul (q x)), a.continuous_toFun.comp q.continuous_toFun⟩
  let f₀ : C(U, ZMod (qNat ^ 2)) := ⟨fun x => f (Additive.ofMul x), f.continuous_toFun⟩
  obtain ⟨b, h⟩ := exists_integralSquare_discrepancy n a₀ f₀ hf
  let j := integralSquareInclusion n
  have hb (x : U) : j (b x) = f (Additive.ofMul x) - (a (Additive.ofMul (q x))).val := h x
  let l : U →ₜ* H2CocycleExtension z :=
    { toFun := fun x => ⟨ULift.up (b x), q x⟩
      map_one' := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change b 1 = 0
          apply integralSquareInclusion_injective n
          rw [hb, map_one q, ofMul_one, ofMul_one, map_zero f, map_zero a, ZMod.val_zero,
            Nat.cast_zero, sub_zero, map_zero j]
        · exact map_one q
      map_mul' x y := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change b (x * y) = b x + b y + (normalizedCocycle z (q x) (q y)).down
          apply integralSquareInclusion_injective n
          rw [map_add j, map_add j, hb, hb, hb,
            integralSquareInclusion_normalizedCocycle, map_mul q]
          rw [show f (Additive.ofMul (x * y)) = f (Additive.ofMul x) + f (Additive.ofMul y)
            from map_add f _ _]
          abel
        · exact map_mul q x y
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact (continuous_uliftUp.comp b.continuous).prodMk q.continuous_toFun }
  refine ⟨l, ?_, fun t => ?_⟩
  · ext x
    rfl
  · have ht : q t = 1 := MonoidHom.mem_ker.mp t.property
    change j (b t) = f (Additive.ofMul t.val)
    rw [hb, ht, ofMul_one, map_zero a, ZMod.val_zero, Nat.cast_zero, sub_zero]

/-- The actual Bockstein vanishes precisely when the original continuous character lifts to
the cyclic-square coefficient group. -/
theorem exists_integralSquare_characterLift_iff_bockstein_eq_zero
    (a : ContinuousH1ZMod (p := qNat) (G := G)) :
    (∃ f : Additive G →ₜ+ ZMod (qNat ^ 2), ∀ g, integralSquareReduction n (f g) = a g) ↔
      integralBockstein n a = 0 := by
  let : NeZero qNat := ⟨n.pos.ne'⟩
  let z := integralBocksteinCocycle n a
  let B := ZMod (qNat ^ 2)
  let j := integralSquareInclusion n
  let q := integralSquareReduction n
  let s (x : ZMod qNat) : B := (x.val : B)
  have hs (x : ZMod qNat) : q (s x) = x := by
    change q (x.val : B) = x
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hs₀ : s 0 = 0 := by
    change ((0 : ZMod qNat).val : B) = 0
    rw [ZMod.val_zero, Nat.cast_zero]
  have hj (x : ZMod qNat) : j x ∈ q.toAddMonoidHom.ker := by
    change j x ∈ (integralSquareReduction n).toAddMonoidHom.ker
    rw [integralSquareReduction_ker]
    exact ⟨x, rfl⟩
  have hj₀ (x : ZMod qNat) : q (j x) = 0 := AddMonoidHom.mem_ker.mp (hj x)
  have hCarry (g h : G) :
      j (normalizedCocycle z g h).down =
        s (a (Additive.ofMul g)) + s (a (Additive.ofMul h)) - s (a (Additive.ofMul (g * h))) :=
    integralSquareInclusion_normalizedCocycle n a g h
  change _ ↔ ContinuousCohomology.π (trivialZModPLifted qNat G) 2 z = 0
  rw [← exists_integralCocycleSection_iff_class_eq_zero z]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨l, hl, _⟩ := exists_integralBocksteinCocycle_lift n (ContinuousMonoidHom.id G) a f
      (fun g => hf (Additive.ofMul g))
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    have hRight (g : G) : (l g).right = g := DFunLike.congr_fun hl g
    have hCoeff : Continuous fun g : G => (l g).left.down := by
      have hProd := (H2CocycleExtension.toProdHomeomorph z).continuous_toFun.comp
        l.continuous_toFun
      exact continuous_uliftDown.comp (continuous_fst.comp hProd)
    have hJ : Continuous j := continuous_of_discreteTopology
    have hS : Continuous s := continuous_of_discreteTopology
    let f : Additive G →ₜ+ B :=
      { toFun := fun g => j (l g.toMul).left.down + s (a g)
        map_zero' := by
          change j (l 1).left.down + s (a 0) = 0
          rw [map_one l, map_zero a, hs₀]
          change j 0 + 0 = 0
          rw [map_zero j, add_zero]
        map_add' g h := by
          change j (l (g.toMul * h.toMul)).left.down + s (a (g + h)) = _
          rw [map_mul]
          change j ((l g.toMul).left.down + (l h.toMul).left.down +
            (normalizedCocycle z (l g.toMul).right (l h.toMul).right).down) + s (a (g + h)) = _
          rw [hRight, hRight, map_add j, map_add j, hCarry]
          change j (l g.toMul).left.down + j (l h.toMul).left.down +
            (s (a g) + s (a h) - s (a (g + h))) + s (a (g + h)) = _
          abel
        continuous_toFun := (hJ.comp hCoeff).add (hS.comp a.continuous_toFun) }
    refine ⟨f, fun g => ?_⟩
    change q (j (l g.toMul).left.down + s (a g)) = a g
    rw [map_add, hj₀, hs, zero_add]

/-- The zero character has zero Bockstein. -/
theorem integralBockstein_zero : integralBockstein (G := G) n 0 = 0 := by
  exact (exists_integralSquare_characterLift_iff_bockstein_eq_zero n 0).mp ⟨0, fun _ => map_zero _⟩

omit [LocallyCompactSpace G] in
private theorem integralNormalizedCocycle_sub_down
    (z w : trivialZModPCocyclesLifted qNat G 2) (g h : G) :
    (normalizedCocycle (z - w) g h).down =
      (normalizedCocycle z g h).down - (normalizedCocycle w g h).down := by
  let C := trivialZModPCochainsLifted qNat G
  change (((C.iCycles 2).hom (z - w)).val 1 g (g * h)).down -
    (((C.iCycles 2).hom (z - w)).val 1 1 1).down = _
  rw [map_sub]
  let d := ((C.iCycles 2).hom z).val
  let e := ((C.iCycles 2).hom w).val
  change (d 1 g (g * h)).down - (e 1 g (g * h)).down -
    ((d 1 1 1).down - (e 1 1 1).down) =
      ((d 1 g (g * h)).down - (d 1 1 1).down) - ((e 1 g (g * h)).down - (e 1 1 1).down)
  abel

omit [LocallyCompactSpace G] in
private theorem normalized_integralBockstein_add_difference
    (a b : ContinuousH1ZMod (p := qNat) (G := G)) (g h : G) :
    let z := integralBocksteinCocycle n (a + b) -
      integralBocksteinCocycle n a - integralBocksteinCocycle n b
    let k (x : G) := integralSquareCarry n (a (Additive.ofMul x)) (b (Additive.ofMul x))
    k (g * h) = k g + k h + (normalizedCocycle z g h).down := by
  intro z k
  let j := integralSquareInclusion n
  apply integralSquareInclusion_injective n
  rw [map_add j, map_add j, integralNormalizedCocycle_sub_down, integralNormalizedCocycle_sub_down,
    map_sub j, map_sub j, integralSquareInclusion_normalizedCocycle,
    integralSquareInclusion_normalizedCocycle, integralSquareInclusion_normalizedCocycle]
  let s (x : ZMod qNat) : ZMod (qNat ^ 2) := x.val
  have hk (x : G) : j (k x) = s (a (Additive.ofMul x)) + s (b (Additive.ofMul x)) -
      s ((a + b) (Additive.ofMul x)) := integralSquareInclusion_carry n _ _
  rw [hk, hk, hk]
  change _ = _ + _ +
    ((s ((a + b) (Additive.ofMul g)) + s ((a + b) (Additive.ofMul h)) -
      s ((a + b) (Additive.ofMul (g * h)))) -
      (s (a (Additive.ofMul g)) + s (a (Additive.ofMul h)) - s (a (Additive.ofMul (g * h)))) -
      (s (b (Additive.ofMul g)) + s (b (Additive.ofMul h)) - s (b (Additive.ofMul (g * h)))))
  abel

/-- The ordinary Bockstein preserves addition of continuous characters. -/
theorem integralBockstein_add (a b : ContinuousH1ZMod (p := qNat) (G := G)) :
    integralBockstein n (a + b) = integralBockstein n a + integralBockstein n b := by
  let z := integralBocksteinCocycle n (a + b) -
    integralBocksteinCocycle n a - integralBocksteinCocycle n b
  let d (x : ZMod qNat × ZMod qNat) : A qNat := ULift.up (integralSquareCarry n x.1 x.2)
  let k : C(G, A qNat) :=
    ⟨fun x => d (a (Additive.ofMul x), b (Additive.ofMul x)),
      (continuous_of_discreteTopology (f := d)).comp
        (a.continuous_toFun.prodMk b.continuous_toFun)⟩
  have hk (g h : G) : k (g * h) = k g + k h + normalizedCocycle z g h :=
    ULift.ext (normalized_integralBockstein_add_difference n a b g h)
  let C := trivialZModPCochainsLifted qNat G
  let c : C.X 1 := homogeneousPrimitive z k
  have hz : (C.toCycles 1 2).hom c = z := by
    apply topModule_mono_injective_lifted (C.iCycles 2)
    calc
      (C.iCycles 2).hom ((C.toCycles 1 2).hom c) = (C.d 1 2).hom c :=
        ConcreteCategory.congr_hom (C.toCycles_i 1 2) c
      _ = (C.iCycles 2).hom z := homogeneousPrimitive_boundary z k hk
  have hzero : ContinuousCohomology.π (trivialZModPLifted qNat G) 2 z = 0 := by
    rw [← hz]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 1 2) c
  change ContinuousCohomology.π (trivialZModPLifted qNat G) 2
    (integralBocksteinCocycle n (a + b) -
      integralBocksteinCocycle n a - integralBocksteinCocycle n b) = 0
    at hzero
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at hzero
  exact hzero

attribute [local instance] continuousH1ZModModule

/-- The ordinary Bockstein commutes with scalar multiplication modulo n. -/
theorem integralBockstein_smul (r : ZMod qNat) (a : ContinuousH1ZMod (p := qNat) (G := G)) :
    integralBockstein n (r • a) = r • integralBockstein n a := by
  let f : ContinuousH1ZMod (p := qNat) (G := G) →+ continuousCohomologyZModPLifted qNat G 2 :=
    { toFun := integralBockstein (G := G) n
      map_zero' := integralBockstein_zero n
      map_add' := integralBockstein_add n }
  exact (f.toZModLinearMap qNat).map_smul r a

end Continuous

end JannsenWingberg
