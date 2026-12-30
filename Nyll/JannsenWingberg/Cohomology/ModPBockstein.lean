/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.FiniteTransgression
public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionSplitting
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # The continuous mod-p Bockstein for the cyclic coefficient extension -/

public section

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation Topology
open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

variable (p : ℕ) [Fact p.Prime]

universe u v

/-- The inclusion of the first coefficient into `ZMod (p ^ 2)` by multiplication by `p`. -/
def modPSquareInclusion : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨
    { toFun := fun n : ℤ => (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2))
      map_zero' := by rw [Int.cast_zero, mul_zero]
      map_add' := fun a b => by rw [Int.cast_add, mul_add] }, by
      change (p : ZMod (p ^ 2)) * ((p : ℤ) : ZMod (p ^ 2)) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_two, ZMod.natCast_self]⟩

/-- The reduction from the prime-square coefficient to its residue. -/
@[expose]
def modPSquareReduction : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

/-- The prime-square inclusion multiplies ordinary residues by `p`. -/
theorem modPSquareInclusion_natCast (n : ℕ) :
    modPSquareInclusion p (n : ZMod p) = ((p * n : ℕ) : ZMod (p ^ 2)) := by
  rw [show (n : ZMod p) = ((n : ℤ) : ZMod p) by rw [Int.cast_natCast], modPSquareInclusion,
    ZMod.lift_coe]
  change (p : ZMod (p ^ 2)) * ((n : ℤ) : ZMod (p ^ 2)) = _
  rw [Int.cast_natCast, Nat.cast_mul]

private theorem modPSquareInclusion_val (a : ZMod p) :
    (modPSquareInclusion p a).val = p * a.val := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : modPSquareInclusion p a = ((p * a.val : ℕ) : ZMod (p ^ 2)) :=
    (congrArg (modPSquareInclusion p) (ZMod.natCast_zmod_val a)).symm.trans
      (modPSquareInclusion_natCast p a.val)
  rw [h, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left a.val_lt hp.pos)]

/-- The prime-square coefficient inclusion is injective. -/
theorem modPSquareInclusion_injective : Function.Injective (modPSquareInclusion p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro a b h
  apply ZMod.val_injective p
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  simpa only [modPSquareInclusion_val] using congrArg ZMod.val h

/-- Every mod-`p` coefficient is the reduction of its standard representative. -/
theorem modPSquareReduction_surjective : Function.Surjective (modPSquareReduction p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro x
  exact ⟨(x.val : ZMod (p ^ 2)), (map_natCast (modPSquareReduction p) _).trans
    (ZMod.natCast_zmod_val x)⟩

/-- The image of the prime-square coefficient inclusion is the kernel of reduction. -/
theorem modPSquareReduction_ker : (modPSquareReduction p).toAddMonoidHom.ker =
    (modPSquareInclusion p).range := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  ext x
  constructor
  · intro hx
    have hx₀ : modPSquareReduction p x = 0 := AddMonoidHom.mem_ker.mp hx
    have hxv : (x.val : ZMod p) = 0 := by
      simpa only [modPSquareReduction, ZMod.castHom_apply, ZMod.cast_eq_val] using hx₀
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hxv
    refine ⟨(m : ZMod p), ?_⟩
    rw [modPSquareInclusion_natCast, ← hm, ZMod.natCast_zmod_val]
  · rintro ⟨a, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    change modPSquareReduction p (modPSquareInclusion p a) = 0
    rw [← ZMod.natCast_zmod_val a, modPSquareInclusion_natCast, map_natCast, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]

/-- The discrepancy between a continuous lift and the standard representative of its
reduction is a continuous function in the first coefficient group. -/
theorem exists_modPSquare_discrepancy {X : Type v} [TopologicalSpace X]
    (a : C(X, ZMod p)) (f : C(X, ZMod (p ^ 2))) (hf : ∀ x, modPSquareReduction p (f x) = a x) :
    ∃ b : C(X, ZMod p), ∀ x, modPSquareInclusion p (b x) = f x - (a x).val := by
  let j := modPSquareInclusion p
  let q := modPSquareReduction p
  let s (x : ZMod p) : ZMod (p ^ 2) := x.val
  let d (x : X) := f x - s (a x)
  have hs (x : ZMod p) : q (s x) = x := by
    let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact (map_natCast q x.val).trans (ZMod.natCast_zmod_val x)
  have hd : Continuous d :=
    f.continuous.sub ((continuous_of_discreteTopology (f := s)).comp a.continuous)
  have hmem (x : X) : d x ∈ j.range := by
    apply (modPSquareReduction_ker p).le
    apply AddMonoidHom.mem_ker.mpr
    change q (f x - s (a x)) = 0
    rw [map_sub, hf, hs, sub_self]
  choose b hb using hmem
  have hj : IsClosedEmbedding j :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (modPSquareInclusion_injective p) (fun _ _ => isClosed_discrete _)
  have hbcont : Continuous b :=
    hj.isEmbedding.continuous_iff.mpr (hd.congr (fun x => (hb x).symm))
  exact ⟨⟨b, hbcont⟩, hb⟩

/-- The carry of the standard representatives in the cyclic coefficient extension. -/
def modPSquareCarry (a b : ZMod p) : ZMod p := (((a.val + b.val) / p : ℕ) : ZMod p)

/-- The carry is the boundary of the standard representatives in the actual coefficient
extension. -/
theorem modPSquareInclusion_carry (a b : ZMod p) :
    modPSquareInclusion p (modPSquareCarry p a b) =
      (a.val : ZMod (p ^ 2)) + (b.val : ZMod (p ^ 2)) - ((a + b).val : ZMod (p ^ 2)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold modPSquareCarry
  rw [modPSquareInclusion_natCast, ← Nat.cast_add, ZMod.val_add]
  have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Nat.mod_add_div (a.val + b.val) p)
  rw [Nat.cast_add] at h
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h))

private theorem modPSquareCarry_cocycle (a b c : ZMod p) :
    modPSquareCarry p a b + modPSquareCarry p (a + b) c =
      modPSquareCarry p b c + modPSquareCarry p a (b + c) := by
  apply modPSquareInclusion_injective p
  rw [map_add, map_add, modPSquareInclusion_carry, modPSquareInclusion_carry,
    modPSquareInclusion_carry, modPSquareInclusion_carry, add_assoc a b c]
  abel

private theorem modPSquareCarry_zero (a : ZMod p) : modPSquareCarry p 0 a = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold modPSquareCarry
  rw [ZMod.val_zero, zero_add, Nat.div_eq_of_lt a.val_lt, Nat.cast_zero]

section Continuous

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

private def modPBocksteinCochain (a : ContinuousH1ZMod (p := p) (G := G)) :
    (trivialZModPCochainsLifted p G).X 2 := by
  let d : (ZMod p × ZMod p) → ULift.{u} (ZMod p) :=
    fun t => ULift.up (modPSquareCarry p t.1 t.2)
  let c : C((G × G) × G, ULift.{u} (ZMod p)) :=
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
private theorem modPBocksteinCochain_mem_cycles (a : ContinuousH1ZMod (p := p) (G := G)) :
    ((trivialZModPCochainsLifted p G).d 2 3).hom (modPBocksteinCochain p a) = 0 := by
  change _ = (0 : (TopRep.resolutionX (trivialZModPLifted p G) 4).ρ.invariants)
  apply Subtype.ext
  ext x y z w
  have hd := TopRep.homogeneousCochains.d_apply (trivialZModPLifted p G) 2
    (modPBocksteinCochain p a)
  rw [congrArg (fun τ => τ x y z w) hd]
  simp only [Nat.reduceAdd, ZeroMemClass.coe_zero, zero_apply]
  apply ULift.ext
  let b (g : G) := a (Additive.ofMul g)
  have hb (g h : G) : b (g * h) = b g + b h :=
    map_add a (Additive.ofMul g) (Additive.ofMul h)
  change modPSquareCarry p (b (y⁻¹ * z)) (b (z⁻¹ * w)) -
      (modPSquareCarry p (b (x⁻¹ * z)) (b (z⁻¹ * w)) -
        (modPSquareCarry p (b (x⁻¹ * y)) (b (y⁻¹ * w)) -
          modPSquareCarry p (b (x⁻¹ * y)) (b (y⁻¹ * z)))) = 0
  rw [← show (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z by group, hb (x⁻¹ * y) (y⁻¹ * z),
    ← show (y⁻¹ * z) * (z⁻¹ * w) = y⁻¹ * w by group, hb (y⁻¹ * z) (z⁻¹ * w)]
  let r := b (x⁻¹ * y)
  let s := b (y⁻¹ * z)
  let t := b (z⁻¹ * w)
  change modPSquareCarry p s t - (modPSquareCarry p (r + s) t -
    (modPSquareCarry p r (s + t) - modPSquareCarry p r s)) = 0
  calc
    _ = (modPSquareCarry p s t + modPSquareCarry p r (s + t)) -
        (modPSquareCarry p r s + modPSquareCarry p (r + s) t) := by abel
    _ = 0 := sub_eq_zero.mpr (modPSquareCarry_cocycle p r s t).symm

/-- The Bockstein representative obtained from the actual prime-square coefficient boundary. -/
noncomputable def modPBocksteinCocycle (a : ContinuousH1ZMod (p := p) (G := G)) :
    trivialZModPCocyclesLifted p G 2 :=
  homogeneousCocycleOfElement (trivialZModPLifted p G) 2
    (modPBocksteinCochain p a) (modPBocksteinCochain_mem_cycles p a)

/-- The continuous mod-`p` class of the cyclic coefficient Bockstein. -/
@[expose]
noncomputable def modPBockstein (a : ContinuousH1ZMod (p := p) (G := G)) :
    continuousCohomologyZModPLifted p G 2 :=
  ContinuousCohomology.π (trivialZModPLifted p G) 2 (modPBocksteinCocycle p a)

omit [LocallyCompactSpace G] in
/-- On consecutive group increments the normalized Bockstein cocycle is the cyclic carry. -/
theorem normalizedCocycle_modPBocksteinCocycle
    (a : ContinuousH1ZMod (p := p) (G := G)) (g h : G) :
    (normalizedCocycle (modPBocksteinCocycle p a) g h).down =
      modPSquareCarry p (a (Additive.ofMul g)) (a (Additive.ofMul h)) := by
  change ((((trivialZModPCochainsLifted p G).iCycles 2).hom
      (modPBocksteinCocycle p a)).val 1 g (g * h)).down -
    ((((trivialZModPCochainsLifted p G).iCycles 2).hom (modPBocksteinCocycle p a)).val 1 1 1).down =
      _
  rw [modPBocksteinCocycle, iCycles_homogeneousCocycleOfElement]
  change modPSquareCarry p (a (Additive.ofMul (1⁻¹ * g))) (a (Additive.ofMul (g⁻¹ * (g * h)))) -
    modPSquareCarry p (a (Additive.ofMul (1⁻¹ * 1 : G))) (a (Additive.ofMul (1⁻¹ * 1 : G))) = _
  simp only [inv_one, one_mul, inv_mul_cancel_left, ofMul_one, map_zero,
    modPSquareCarry_zero, sub_zero]

omit [LocallyCompactSpace G] in
private theorem modPSquareInclusion_normalizedCocycle
    (a : ContinuousH1ZMod (p := p) (G := G)) (g h : G) :
    modPSquareInclusion p (normalizedCocycle (modPBocksteinCocycle p a) g h).down =
      ((a (Additive.ofMul g)).val : ZMod (p ^ 2)) + (a (Additive.ofMul h)).val -
        (a (Additive.ofMul (g * h))).val := by
  rw [normalizedCocycle_modPBocksteinCocycle, modPSquareInclusion_carry]
  rw [show a (Additive.ofMul (g * h)) = a (Additive.ofMul g) + a (Additive.ofMul h)
    from map_add a _ _]

omit [LocallyCompactSpace G] in
/-- An ambient prime-square lift of a reduced character lifts into the Bockstein extension.
On the kernel the Bockstein coordinate recovers the original prime-square value. -/
theorem exists_modPBocksteinCocycle_lift {U : Type v} [Group U] [TopologicalSpace U]
    (q : U →ₜ* G) (a : ContinuousH1ZMod (p := p) (G := G)) (f : Additive U →ₜ+ ZMod (p ^ 2))
    (hf : ∀ x : U, modPSquareReduction p (f (Additive.ofMul x)) = a (Additive.ofMul (q x))) :
    let z := modPBocksteinCocycle p a
    ∃ l : U →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp l = q ∧
      ∀ n : q.toMonoidHom.ker,
        modPSquareInclusion p (l n).left.down = f (Additive.ofMul n.val) := by
  intro z
  let a₀ : C(U, ZMod p) :=
    ⟨fun x => a (Additive.ofMul (q x)), a.continuous_toFun.comp q.continuous_toFun⟩
  let f₀ : C(U, ZMod (p ^ 2)) := ⟨fun x => f (Additive.ofMul x), f.continuous_toFun⟩
  obtain ⟨b, h⟩ := exists_modPSquare_discrepancy p a₀ f₀ hf
  let j := modPSquareInclusion p
  have hb (x : U) : j (b x) = f (Additive.ofMul x) - (a (Additive.ofMul (q x))).val := h x
  let l : U →ₜ* H2CocycleExtension z :=
    { toFun := fun x => ⟨ULift.up (b x), q x⟩
      map_one' := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change b 1 = 0
          apply modPSquareInclusion_injective p
          rw [hb, map_one q, ofMul_one, ofMul_one, map_zero f, map_zero a, ZMod.val_zero,
            Nat.cast_zero, sub_zero, map_zero j]
        · exact map_one q
      map_mul' x y := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change b (x * y) = b x + b y + (normalizedCocycle z (q x) (q y)).down
          apply modPSquareInclusion_injective p
          rw [map_add j, map_add j, hb, hb, hb, modPSquareInclusion_normalizedCocycle, map_mul q]
          rw [show f (Additive.ofMul (x * y)) = f (Additive.ofMul x) + f (Additive.ofMul y)
            from map_add f _ _]
          abel
        · exact map_mul q x y
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact (continuous_uliftUp.comp b.continuous).prodMk q.continuous_toFun }
  refine ⟨l, ?_, fun n => ?_⟩
  · ext x
    rfl
  · have hn : q n = 1 := MonoidHom.mem_ker.mp n.property
    change j (b n) = f (Additive.ofMul n.val)
    rw [hb, hn, ofMul_one, map_zero a, ZMod.val_zero, Nat.cast_zero, sub_zero]

/-- The actual Bockstein vanishes precisely when the original continuous character lifts to
the prime-square coefficient group. -/
theorem exists_modPSquare_characterLift_iff_bockstein_eq_zero
    (a : ContinuousH1ZMod (p := p) (G := G)) :
    (∃ f : Additive G →ₜ+ ZMod (p ^ 2), ∀ g, modPSquareReduction p (f g) = a g) ↔
      modPBockstein p a = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let z := modPBocksteinCocycle p a
  let B := ZMod (p ^ 2)
  let j := modPSquareInclusion p
  let q := modPSquareReduction p
  let s (x : ZMod p) : B := (x.val : B)
  have hs (x : ZMod p) : q (s x) = x := by
    change q (x.val : B) = x
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hs₀ : s 0 = 0 := by
    change ((0 : ZMod p).val : B) = 0
    rw [ZMod.val_zero, Nat.cast_zero]
  have hj (x : ZMod p) : j x ∈ q.toAddMonoidHom.ker := by
    change j x ∈ (modPSquareReduction p).toAddMonoidHom.ker
    rw [modPSquareReduction_ker]
    exact ⟨x, rfl⟩
  have hj₀ (x : ZMod p) : q (j x) = 0 := AddMonoidHom.mem_ker.mp (hj x)
  have hCarry (g h : G) :
      j (normalizedCocycle z g h).down =
        s (a (Additive.ofMul g)) + s (a (Additive.ofMul h)) - s (a (Additive.ofMul (g * h))) :=
    modPSquareInclusion_normalizedCocycle p a g h
  change _ ↔ ContinuousCohomology.π (trivialZModPLifted p G) 2 z = 0
  rw [← H2CocycleExtension.exists_section_iff_π_eq_zero z]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨l, hl, _⟩ := exists_modPBocksteinCocycle_lift p (ContinuousMonoidHom.id G) a f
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
theorem modPBockstein_zero : modPBockstein (G := G) p 0 = 0 := by
  exact (exists_modPSquare_characterLift_iff_bockstein_eq_zero p 0).mp ⟨0, fun _ => map_zero _⟩

omit [LocallyCompactSpace G] in
private theorem normalizedCocycle_sub_down (z w : trivialZModPCocyclesLifted p G 2) (g h : G) :
    (normalizedCocycle (z - w) g h).down =
      (normalizedCocycle z g h).down - (normalizedCocycle w g h).down := by
  let C := trivialZModPCochainsLifted p G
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
private theorem normalized_modPBockstein_add_difference
    (a b : ContinuousH1ZMod (p := p) (G := G)) (g h : G) :
    let z := modPBocksteinCocycle p (a + b) - modPBocksteinCocycle p a - modPBocksteinCocycle p b
    let k (x : G) := modPSquareCarry p (a (Additive.ofMul x)) (b (Additive.ofMul x))
    k (g * h) = k g + k h + (normalizedCocycle z g h).down := by
  intro z k
  let j := modPSquareInclusion p
  apply modPSquareInclusion_injective p
  rw [map_add j, map_add j, normalizedCocycle_sub_down, normalizedCocycle_sub_down,
    map_sub j, map_sub j, modPSquareInclusion_normalizedCocycle,
    modPSquareInclusion_normalizedCocycle, modPSquareInclusion_normalizedCocycle]
  let s (x : ZMod p) : ZMod (p ^ 2) := x.val
  have hk (x : G) : j (k x) = s (a (Additive.ofMul x)) + s (b (Additive.ofMul x)) -
      s ((a + b) (Additive.ofMul x)) := modPSquareInclusion_carry p _ _
  rw [hk, hk, hk]
  change _ = _ + _ +
    ((s ((a + b) (Additive.ofMul g)) + s ((a + b) (Additive.ofMul h)) -
      s ((a + b) (Additive.ofMul (g * h)))) -
      (s (a (Additive.ofMul g)) + s (a (Additive.ofMul h)) - s (a (Additive.ofMul (g * h)))) -
      (s (b (Additive.ofMul g)) + s (b (Additive.ofMul h)) - s (b (Additive.ofMul (g * h)))))
  abel

/-- The ordinary Bockstein preserves addition of continuous characters. -/
theorem modPBockstein_add (a b : ContinuousH1ZMod (p := p) (G := G)) :
    modPBockstein p (a + b) = modPBockstein p a + modPBockstein p b := by
  let z := modPBocksteinCocycle p (a + b) - modPBocksteinCocycle p a - modPBocksteinCocycle p b
  let d (x : ZMod p × ZMod p) : A p := ULift.up (modPSquareCarry p x.1 x.2)
  let k : C(G, A p) :=
    ⟨fun x => d (a (Additive.ofMul x), b (Additive.ofMul x)),
      (continuous_of_discreteTopology (f := d)).comp
        (a.continuous_toFun.prodMk b.continuous_toFun)⟩
  have hk (g h : G) : k (g * h) = k g + k h + normalizedCocycle z g h :=
    ULift.ext (normalized_modPBockstein_add_difference p a b g h)
  let C := trivialZModPCochainsLifted p G
  let c : C.X 1 := homogeneousPrimitive z k
  have hz : (C.toCycles 1 2).hom c = z := by
    apply topModule_mono_injective_lifted (C.iCycles 2)
    calc
      (C.iCycles 2).hom ((C.toCycles 1 2).hom c) = (C.d 1 2).hom c :=
        ConcreteCategory.congr_hom (C.toCycles_i 1 2) c
      _ = (C.iCycles 2).hom z := homogeneousPrimitive_boundary z k hk
  have hzero : ContinuousCohomology.π (trivialZModPLifted p G) 2 z = 0 := by
    rw [← hz]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 1 2) c
  change ContinuousCohomology.π (trivialZModPLifted p G) 2
    (modPBocksteinCocycle p (a + b) - modPBocksteinCocycle p a - modPBocksteinCocycle p b) = 0
    at hzero
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at hzero
  exact hzero

attribute [local instance] continuousH1ZModModule

/-- The ordinary Bockstein commutes with scalar multiplication modulo `p`. -/
theorem modPBockstein_smul (r : ZMod p) (a : ContinuousH1ZMod (p := p) (G := G)) :
    modPBockstein p (r • a) = r • modPBockstein p a := by
  let f : ContinuousH1ZMod (p := p) (G := G) →+ continuousCohomologyZModPLifted p G 2 :=
    { toFun := modPBockstein (G := G) p
      map_zero' := modPBockstein_zero p
      map_add' := modPBockstein_add p }
  exact (f.toZModLinearMap p).map_smul r a

end Continuous

end JannsenWingberg
