/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Nyll.ProCGroups.Abelian.FiniteBidual
public import Nyll.JannsenWingberg.Cohomology.CharacterCupSkew
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Lifting.ClassTwoGeneration
public import Nyll.JannsenWingberg.Lifting.ClassTwoKernelCharacterConverse
public import Nyll.JannsenWingberg.Lifting.ClassTwoQuotient

/-! # The relation on power and commutator coordinates -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open scoped BigOperators commutatorElement IsMulCommutative

noncomputable section

/-- Finite cyclic characters separate every finite module over the same cyclic
coefficient ring. The original circle character takes values in its `Q`-torsion,
which is identified with `ZMod Q` by the standard character. -/
theorem exists_finiteZMod_dual_ne_zero (Q : ℕ) [NeZero Q]
    {M : Type*} [AddCommGroup M] [Module (ZMod Q) M] [Finite M]
    {x : M} (hx : x ≠ 0) : ∃ f : Module.Dual (ZMod Q) M, f x ≠ 0 := by
  classical
  let : TopologicalSpace (Multiplicative M) := ⊥
  let : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  have hNot : ¬ ∀ χ : PontryaginDual (Multiplicative M),
      χ (Multiplicative.ofAdd x) = χ 1 := by
    intro h
    exact hx (congrArg Multiplicative.toAdd
      (ProCGroups.Duality.finite_characters_separate (Multiplicative M) h))
  obtain ⟨χ, hχ⟩ := not_forall.mp hNot
  have hPower (a : Multiplicative M) : a ^ Q = 1 := by
    change Q • a.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero Q a.toAdd
  have hχPower (a : Multiplicative M) : χ a ^ Q = 1 := by
    rw [← map_pow, hPower, map_one]
  let ψ : Multiplicative M →* rootsOfUnity Q Circle :=
    { toFun := fun a => rootsOfUnity.mkOfPowEq (χ a) (hχPower a)
      map_one' := rootsOfUnity.coe_injective (map_one χ)
      map_mul' := fun a b => rootsOfUnity.coe_injective (map_mul χ a b) }
  let e : Multiplicative (ZMod Q) ≃* rootsOfUnity Q Circle :=
    MulEquiv.ofBijective (ZMod.rootsOfUnityAddChar Q).toMonoidHom
      (bijective_rootsOfUnityAddChar Q)
  let f : M →+ ZMod Q := (e.symm.toMonoidHom.comp ψ).toAdditive
  refine ⟨f.toZModLinearMap Q, ?_⟩
  intro h
  have he : e.symm (ψ (Multiplicative.ofAdd x)) = 1 := h
  have hψ : ψ (Multiplicative.ofAdd x) = 1 :=
    (_root_.map_eq_one_iff e.symm e.symm.injective).mp he
  have hv : χ (Multiplicative.ofAdd x) = 1 :=
    congrArg (fun z : rootsOfUnity Q Circle => (z.val : Circle)) hψ
  exact hχ (hv.trans (map_one χ).symm)

/-- Annihilators determine submodules of a finite cyclic-coefficient module.
Separation is applied to the actual quotient, without a freeness assumption. -/
theorem finiteZMod_dualAnnihilator_injective (Q : ℕ) [NeZero Q]
    (M : Type*) [AddCommGroup M] [Module (ZMod Q) M] [Finite M] :
    Function.Injective (fun S : Submodule (ZMod Q) M => S.dualAnnihilator) := by
  have hLe (S T : Submodule (ZMod Q) M)
      (h : S.dualAnnihilator ≤ T.dualAnnihilator) : T ≤ S := by
    intro x hx
    by_contra hxs
    have hq : S.mkQ x ≠ 0 := fun hz =>
      hxs ((Submodule.Quotient.mk_eq_zero S).mp hz)
    let : Finite (M ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
    obtain ⟨f, hf⟩ := exists_finiteZMod_dual_ne_zero Q hq
    let l : Module.Dual (ZMod Q) M := f.comp S.mkQ
    have hl : l ∈ S.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator l).mpr (fun y hy => by
        change f (S.mkQ y) = 0
        rw [show S.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hy, map_zero])
    exact hf ((Submodule.mem_dualAnnihilator l).mp (h hl) x hx)
  intro S T h
  exact le_antisymm (hLe T S h.symm.le) (hLe S T h.le)

variable {p d : ℕ}
local notation "R" => ZMod p
local notation "V" => Multiplicative (Fin d → R)
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
local notation "I" => Fin d ⊕ P
local notation "W" => I → R

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

private def classTwoTraceVector
    (Bock : ContinuousH1ZMod (p := p) (G := G) →
      continuousCohomologyZModPLifted p G 2) (r : G →ₜ* V)
    (tr : continuousCohomologyZModPLifted p G 2 →ₗ[R] R) : W :=
  let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
  Sum.elim (fun i => tr (Bock (a i)))
    (fun t => -tr (continuousH1CupClassLifted (a t.val.2) (a t.val.1)))

omit [LocallyCompactSpace G] in
private theorem classTwoTraceVector_eval [NeZero p]
    (Bock : ContinuousH1ZMod (p := p) (G := G) →
      continuousCohomologyZModPLifted p G 2) (r : G →ₜ* V)
    (tr : continuousCohomologyZModPLifted p G 2 →ₗ[R] R) (f : Module.Dual R W) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let B := Pi.basisFun R I
    let b (i : Fin d) := f (B (.inl i))
    let w (t : Fin d × Fin d) :=
      if h : t.1 < t.2 then -f (B (.inr ⟨t, h⟩)) else 0
    f (classTwoTraceVector Bock r tr) =
      tr ((∑ i, (b i).val • Bock (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) := by
  intro a B b w
  have hSum : classTwoTraceVector Bock r tr =
      ∑ i : I, classTwoTraceVector Bock r tr i • B i := by
    symm
    simpa only [B, Pi.basisFun_repr] using B.sum_repr (classTwoTraceVector Bock r tr)
  rw [hSum, map_sum, Fintype.sum_sum_type, map_add, map_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change f (tr (Bock (a i)) • B (.inl i)) =
      tr ((b i).val • Bock (a i))
    rw [map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  · have hw (t : Fin d × Fin d) :
        tr ((w t).val • continuousH1CupClassLifted (a t.2) (a t.1)) =
          if h : t.1 < t.2 then
            f (classTwoTraceVector Bock r tr (.inr ⟨t, h⟩) • B (.inr ⟨t, h⟩)) else 0 := by
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      by_cases ht : t.1 < t.2
      · simp only [w, dite_eq_left ht, map_smul, smul_eq_mul, classTwoTraceVector, a, Sum.elim_inr]
        ring
      · simp only [w, dite_eq_right ht, zero_mul]
    simp_rw [hw]
    rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
    apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun t : Fin d × Fin d => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
    intro t
    rfl

/-- The same coordinate construction uses the actual scalar-character criterion supplied
by either cyclic coefficient representative. No linear splitting of cocycles is chosen. -/
private theorem exists_classTwoCoordinatePresentation_of_scalarTests (hp : 0 < p)
    (Bock : ContinuousH1ZMod (p := p) (G := G) →
      continuousCohomologyZModPLifted p G 2)
    (r : G →ₜ* V) (hSurj : Function.Surjective r)
    (_hKer : r.toMonoidHom.ker = closedPowerCommutator p G)
    (tr : continuousCohomologyZModPLifted p G 2 →ₗ[R] R) (_htr : Function.Injective tr)
    (hScalar : ∀ (b : Fin d → R) (c : Fin d → Fin d → R),
      let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
      let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
      let N := (LowerQCentral.term (G := G) p 2).topologicalClosure
      let : N.Normal := Subgroup.is_normal_topologicalClosure _
      let j := ProCGroups.ContinuousMonoidHom.quotientMk N
      ∀ [DiscreteTopology (G ⧸ N)] (q : G ⧸ N →ₜ* V) (_hq : q.comp j = r)
        (_hSurj : Function.Surjective q)
        (_hCentral : q.toMonoidHom.ker ≤ Subgroup.center (G ⧸ N))
        (y : Fin d → G ⧸ N) (_hy : ∀ i, q (y i) = finiteClassTwoBasis i),
        (∃ χ : q.toMonoidHom.ker →* Multiplicative R,
          (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i) ∧
          ∀ i j, i < j → ∀ x : q.toMonoidHom.ker,
            x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j) ↔
        ((∑ i, (b i).val • Bock (a i)) +
          ∑ k : Fin d × Fin d, (w k).val •
            continuousH1CupClassLifted (a k.2) (a k.1)) = 0) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let ρ : W := Sum.elim (fun i => tr (Bock (a i)))
      (fun t => tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2)))
    let N := (LowerQCentral.term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ (q : G ⧸ N →ₜ* V) (y : Fin d → G ⧸ N)
      (e : (W ⧸ Submodule.span R {ρ}) ≃+ Additive q.toMonoidHom.ker),
      q.comp j = r ∧ (∀ i, q (y i) = finiteClassTwoBasis i) ∧
      (∀ i : Fin d, ((e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul).val = y i ^ p) ∧
      ∀ t : P, ((e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul).val =
        ⁅y t.val.1, y t.val.2⁆ := by
  classical
  intro a ρ N inst j
  let : NeZero p := ⟨hp.ne'⟩
  have hρ : ρ = classTwoTraceVector Bock r tr := by
    funext i
    cases i with
    | inl i => rfl
    | inr t =>
      change tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2)) =
        -tr (continuousH1CupClassLifted (a t.val.2) (a t.val.1))
      rw [continuousH1CupClassLifted_eq_neg_swap (a t.val.1) (a t.val.2), map_neg]
  obtain ⟨hDiscrete, q, hqr, hq, hKer, hCentral, hExp⟩ :
      ∃ (_ : DiscreteTopology (G ⧸ N)) (q : G ⧸ N →ₜ* V),
        q.comp j = r ∧ Function.Surjective q ∧
          q.toMonoidHom.ker = closedPowerCommutator p (G ⧸ N) ∧
          q.toMonoidHom.ker ≤ Subgroup.center (G ⧸ N) ∧
          ∀ x ∈ q.toMonoidHom.ker, x ^ p = 1 :=
    exists_integralClassTwoQuotient ⟨p, hp⟩ r hSurj _hKer
  let : DiscreteTopology (G ⧸ N) := hDiscrete
  let C := G ⧸ N
  let H := q.toMonoidHom.ker
  let : IsMulCommutative H := ⟨⟨fun x z => Subtype.ext
    (Subgroup.mem_center_iff.mp (hCentral z.property) x.val)⟩⟩
  let : AddCommGroup (Additive H) := inferInstance
  let : Module R (Additive H) :=
    AddCommGroup.zmodModule (fun x => Subtype.ext (hExp x.toMul.val x.toMul.property))
  obtain ⟨y, hy⟩ : ∃ y : Fin d → C, ∀ i, q (y i) = finiteClassTwoBasis i :=
    ⟨fun i => (hq (finiteClassTwoBasis i)).choose,
      fun i => (hq (finiteClassTwoBasis i)).choose_spec⟩
  let power (i : Fin d) : H :=
    ⟨y i ^ p, MonoidHom.mem_ker.mpr ((map_pow q (y i) p).trans (finiteCoordinateQuotient_pow _))⟩
  let bracket (t : P) : H := ⟨⁅y t.val.1, y t.val.2⁆, MonoidHom.mem_ker.mpr (by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))⟩
  let B := Pi.basisFun R I
  let gen : I → Additive H := Sum.elim (fun i => Additive.ofMul (power i))
    (fun t => Additive.ofMul (bracket t))
  let θ : W →ₗ[R] Additive H := B.constr R gen
  have hθ (i : I) : θ.toFun (B i) = gen i := B.constr_basis R gen i
  have hGenerated : closedPowerCommutator p C = Subgroup.closure
      (Set.range (fun i => y i ^ p) ∪ Set.range (fun t : P => ⁅y t.val.1, y t.val.2⁆)) :=
    closedPowerCommutator_eq_closure_integralClassTwo_coordinates
      ⟨p, hp⟩ q.toMonoidHom hCentral hExp y hy
  have hθSurj : Function.Surjective θ.toFun := by
    let θₘ : Multiplicative W →* C := H.subtype.comp θ.toAddMonoidHom.toMultiplicativeLeft
    have hRange : H ≤ θₘ.range := by
      change q.toMonoidHom.ker ≤ _
      rw [hKer, hGenerated, Subgroup.closure_le]
      rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Multiplicative.ofAdd (B (.inl i)),
          congrArg (fun x : Additive H => x.toMul.val) (hθ _)⟩
      · exact ⟨Multiplicative.ofAdd (B (.inr t)),
          congrArg (fun x : Additive H => x.toMul.val) (hθ _)⟩
    intro x
    obtain ⟨w, hw⟩ := show x.toMul.val ∈ θₘ.range from hRange x.toMul.property
    exact ⟨w.toAdd, Subtype.ext hw⟩
  have hFactor (f : Module.Dual R W) :
      (∃ g : Module.Dual R (Additive H), g.comp θ = f) ↔ f ρ = 0 := by
    let b (i : Fin d) := f (B (.inl i))
    let c (i j : Fin d) := if h : i < j then f (B (.inr ⟨(i, j), h⟩)) else 0
    let w (t : Fin d × Fin d) := if t.1 < t.2 then -c t.1 t.2 else 0
    have hTrace : f ρ =
        tr ((∑ i, (b i).val • Bock (a i)) +
          ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) := by
      have hw (k : Fin d × Fin d) :
          w k = if h : k.1 < k.2 then -f (B (.inr ⟨k, h⟩)) else 0 := by
        change (if k.1 < k.2 then -c k.1 k.2 else 0) = _
        by_cases hk : k.1 < k.2
        · simp only [c, ite_eq_left hk, dite_eq_left hk]
        · simp only [ite_eq_right hk, dite_eq_right hk]
      rw [hρ]
      simpa only [hw] using classTwoTraceVector_eval Bock r tr f
    have hTest := hScalar b c q hqr hq hCentral y hy
    rw [hTrace, ← map_zero tr, _htr.eq_iff, ← hTest]
    constructor
    · rintro ⟨g, hg⟩
      let χ := g.toAddMonoidHom.toMultiplicativeRight
      refine ⟨χ, ?_, ?_⟩
      · intro i x hx
        have he : x = power i := Subtype.ext hx
        rw [he]
        have h : g.toFun (θ.toFun (B (.inl i))) = f (B (.inl i)) :=
          DFunLike.congr_fun hg (B (.inl i))
        exact (congrArg g.toFun (hθ (.inl i))).symm.trans h
      · intro i j₀ hij x hx
        let t : P := ⟨(i, j₀), hij⟩
        have he : x = bracket t := Subtype.ext hx
        rw [he]
        change g.toFun (gen (.inr t)) = c i j₀
        rw [show c i j₀ = f (B (.inr t)) from dite_eq_left hij]
        have h : g.toFun (θ.toFun (B (.inr t))) = f (B (.inr t)) :=
          DFunLike.congr_fun hg (B (.inr t))
        exact (congrArg g.toFun (hθ (.inr t))).symm.trans h
    · rintro ⟨χ, hb, hc⟩
      let g := (MonoidHom.toAdditiveLeft χ).toZModLinearMap p
      refine ⟨g, B.ext fun i => ?_⟩
      change g.toFun (θ.toFun (B i)) = f (B i)
      rw [hθ]
      cases i with
      | inl i => exact hb i (power i) rfl
      | inr t =>
        change (χ (bracket t)).toAdd = f (B (.inr t))
        rw [hc t.val.1 t.val.2 t.property (bracket t) rfl]
        exact dite_eq_left t.property
  have hK : LinearMap.ker θ = Submodule.span R {ρ} := by
    apply finiteZMod_dualAnnihilator_injective p W
    change (LinearMap.ker θ).dualAnnihilator = (Submodule.span R {ρ}).dualAnnihilator
    rw [← θ.range_dualMap_eq_dualAnnihilator_ker_of_surjective hθSurj]
    ext f
    rw [Submodule.mem_dualAnnihilator]
    change (∃ g : Module.Dual R (Additive H), g.comp θ = f) ↔ _
    rw [hFactor]
    have hs (hf : f ρ = 0) : Submodule.span R {ρ} ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hf))
    exact ⟨fun hf _ hx => LinearMap.mem_ker.mp (hs hf hx),
      fun hf => hf ρ (Submodule.subset_span (Set.mem_singleton _))⟩
  let e := θ.quotKerEquivOfSurjective hθSurj
  let e' : (W ⧸ Submodule.span R {ρ}) ≃ₗ[R] Additive H :=
    (Submodule.quotEquivOfEq _ _ hK.symm).trans e
  have hBasis (i : I) : e'.toFun (Submodule.Quotient.mk (Pi.single i 1)) = gen i := by
    change e.toFun (Submodule.quotEquivOfEq _ _ hK.symm
      (Submodule.Quotient.mk (Pi.single i 1))) = gen i
    rw [Submodule.quotEquivOfEq_mk]
    refine (LinearMap.quotKerEquivOfSurjective_apply_mk θ hθSurj _).trans ?_
    change θ.toFun (Pi.single i 1) = gen i
    simpa only [B, Pi.basisFun_apply] using hθ i
  refine ⟨q, y, e'.toAddEquiv, hqr, hy, ?_, ?_⟩
  · intro i
    exact congrArg (fun x : Additive H => x.toMul.val) (hBasis (Sum.inl i))
  · intro t
    exact congrArg (fun x : Additive H => x.toMul.val) (hBasis (Sum.inr t))

/-- With a faithful degree-two trace at the same positive modulus `Q`, the kernel of
its actual second closed quotient has the presentation by traced integral Bocksteins and
ordered cups. The original first map, quotient, basis powers and commutators are retained. -/
theorem exists_integralClassTwoCoordinatePresentation (Q : ℕ+)
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ))) (hSurj : Function.Surjective r)
    (_hKer : r.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) G)
    (tr : continuousCohomologyZModPLifted (Q : ℕ) G 2 →ₗ[ZMod (Q : ℕ)] ZMod (Q : ℕ))
    (_htr : Function.Injective tr) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let ρ : ((Fin d ⊕ P) → ZMod (Q : ℕ)) := Sum.elim (fun i => tr (integralBockstein Q (a i)))
      (fun t => tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2)))
    let N := (LowerQCentral.term (G := G) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ (q : G ⧸ N →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ))) (y : Fin d → G ⧸ N)
      (e : (((Fin d ⊕ P) → ZMod (Q : ℕ)) ⧸ Submodule.span (ZMod (Q : ℕ)) {ρ}) ≃+
        Additive q.toMonoidHom.ker),
      q.comp j = r ∧ (∀ i, q (y i) = finiteClassTwoBasis i) ∧
      (∀ i : Fin d, ((e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul).val =
        y i ^ (Q : ℕ)) ∧
      ∀ t : P, ((e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul).val =
        ⁅y t.val.1, y t.val.2⁆ := by
  exact exists_classTwoCoordinatePresentation_of_scalarTests Q.pos (integralBockstein Q)
    r hSurj _hKer tr _htr
    (fun b c => integral_classTwoKernelCharacter_iff_cup_bockstein_eq_zero Q r b c)

variable [Fact p.Prime]

/-- With a faithful degree-two trace, the kernel of the actual second closed quotient has a
presentation on the basis powers and ordered commutators. The relation vector has the
traced Bockstein and ordered cup coordinates. -/
theorem exists_classTwoCoordinatePresentation
    (r : G →ₜ* V) (hSurj : Function.Surjective r)
    (_hKer : r.toMonoidHom.ker = closedPowerCommutator p G)
    (tr : continuousCohomologyZModPLifted p G 2 →ₗ[R] R) (_htr : Function.Injective tr) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let ρ : W := Sum.elim (fun i => tr (modPBockstein p (a i)))
      (fun t => tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2)))
    let N := (LowerQCentral.term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ (q : G ⧸ N →ₜ* V) (y : Fin d → G ⧸ N)
      (e : (W ⧸ Submodule.span R {ρ}) ≃+ Additive q.toMonoidHom.ker),
      q.comp j = r ∧ (∀ i, q (y i) = finiteClassTwoBasis i) ∧
      (∀ i : Fin d, ((e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul).val = y i ^ p) ∧
      ∀ t : P, ((e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul).val =
        ⁅y t.val.1, y t.val.2⁆ := by
  exact exists_classTwoCoordinatePresentation_of_scalarTests (Fact.out : p.Prime).pos
    (modPBockstein p) r hSurj _hKer tr _htr
    (fun b c => classTwoKernelCharacter_iff_cup_bockstein_eq_zero r b c)

end

end JannsenWingberg
