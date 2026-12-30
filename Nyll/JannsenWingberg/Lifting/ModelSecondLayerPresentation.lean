/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelH2Trace
public import Nyll.JannsenWingberg.Lifting.ClassTwoCoordinatePresentation
public import Nyll.JannsenWingberg.Lifting.ModelScalarFirstLayer
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterCoordinates
public import Nyll.JannsenWingberg.Lifting.ClassTwoPresentationComparison
public import Nyll.JannsenWingberg.Lifting.FirstLayerDuality
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Equiv.Basic

/-! # The marked second-layer presentation of the model -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)
open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p
local notation "R" => ZMod p
local notation "R₂" => ZMod (p ^ 2)

attribute [local instance] continuousH1ZModModule

/-- Enumerate the two scalar coordinates and the regular coordinates by a finite ordinal. -/
@[expose] def scalarFirstCoordinatesPi {Δ : Type*} {d : ℕ}
    (ν : Fin d ≃ Option (Option Δ)) : ScalarFirstCoordinates p Δ ≃*
      Multiplicative (Fin d → R) :=
  let a : (Option Δ → R) ≃ₗ[R] R × (Δ → R) := LinearEquiv.piOptionEquivProd R
  let b : (Option (Option Δ) → R) ≃ₗ[R] R × (R × (Δ → R)) :=
    (LinearEquiv.piOptionEquivProd R).trans ((LinearEquiv.refl R R).prodCongr a)
  let e := (LinearEquiv.piCongrLeft R (fun _ : Option (Option Δ) => R) ν).trans b
  { toFun := fun x => Multiplicative.ofAdd (e.symm (x.1.toAdd, x.2.toAdd))
    invFun := fun v => (Multiplicative.ofAdd (e v.toAdd).1, Multiplicative.ofAdd (e v.toAdd).2)
    left_inv := fun x => by
      have hx := e.apply_symm_apply (x.1.toAdd, x.2.toAdd)
      exact Prod.ext (congrArg (Multiplicative.ofAdd ∘ Prod.fst) hx)
        (congrArg (Multiplicative.ofAdd ∘ Prod.snd) hx)
    right_inv := fun v => congrArg Multiplicative.ofAdd (e.symm_apply_apply v.toAdd)
    map_mul' := fun x y => congrArg Multiplicative.ofAdd
      (e.symm.map_add (x.1.toAdd, x.2.toAdd) (y.1.toAdd, y.2.toAdd)) }

/-- The enumeration reads the unramified coordinate, the cyclotomic coordinate, and the
regular coordinate at the designated tame element. -/
theorem scalarFirstCoordinatesPi_apply {Δ : Type*} {d : ℕ}
    (ν : Fin d ≃ Option (Option Δ)) (x : ScalarFirstCoordinates p Δ) (i : Fin d) :
    (scalarFirstCoordinatesPi p ν x).toAdd i =
      (ν i).elim x.1.toAdd (fun j => j.elim x.2.toAdd.1 x.2.toAdd.2) := by
  simp only [scalarFirstCoordinatesPi, MulEquiv.coe_mk, LinearEquiv.symm_trans_apply]
  change (Equiv.piCongrLeft (fun _ : Option (Option Δ) => R) ν).symm _ i = _
  rw [Equiv.piCongrLeft_symm_apply]
  cases ν i with
  | none => rfl
  | some j => cases j <;> rfl

variable {d : ℕ}
local notation "V" => Multiplicative (Fin d → R)
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
local notation "W" => (Fin d ⊕ P) → R

/-- The concrete scalar quotient marks the first layer of the actual model. Its second layer
is the module of basis powers and ordered commutators modulo the traced relation. The trace
is computed by weighted evaluation on the model's relator kernel. -/
theorem exists_modelSecondLayerPresentation
    (hp : 2 < p) (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup T) [Fintype (T ⧸ J.toSubgroup)]
    (s : (T ⧸ J.toSubgroup) → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (ν : Fin d ≃ Option (Option (T ⧸ J.toSubgroup)))
    {S : Type} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x,
      scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x)) :
    let π := tameProjection p h
    let X := (markedPreimage π J).toSubgroup
    let πF := π.comp (fromRelativeFree p h)
    let U := (markedPreimage πF J).toSubgroup
    let jF : U →ₜ* X := markedRestriction (πE := πF) (πG := π) (fromRelativeFree p h) rfl J
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
    ∃ (r : X →ₜ* V) (tr : continuousCohomologyZModPLifted p X 2 →ₗ[R] R),
      Function.Surjective r ∧ r.toMonoidHom.ker = closedPowerCommutator p X ∧
      Function.Injective tr ∧
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν (scalarTargetReduction p q β eC
        ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩)) ∧
      (∀ (z : trivialZModPCocyclesLifted p X 2) (l : U →ₜ* H2CocycleExtension z)
        (hl : (H2CocycleExtension.projection z).comp l = jF),
        tr (ContinuousCohomology.π (trivialZModPLifted p X) 2 z) =
          modelCharacterTrace χR (relatorKernelEvaluation p h J s
            (invariantKernelCharacterOfLift jF z l hl))) ∧
      let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
      let ρ : W := Sum.elim (fun i => tr (modPBockstein p (a i)))
        (fun t => tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2)))
      ∃ (q₂ : X ⧸ N →ₜ* V) (y : Fin d → X ⧸ N)
        (e : (W ⧸ Submodule.span R {ρ}) ≃+ Additive q₂.toMonoidHom.ker),
        q₂.comp j = r ∧ (∀ i, q₂ (y i) = finiteClassTwoBasis i) ∧
        (∀ i : Fin d, ((e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul).val =
          y i ^ p) ∧
        ∀ t : P, ((e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul).val =
          ⁅y t.val.1, y t.val.2⁆ := by
  intro π X πF U jF N inst j χR
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  let : T2Space X := inferInstanceAs
    (T2Space (↥(markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))))
  let : (closedPowerCommutator p X).Normal := closedPowerCommutator_normal p X
  let : IsClosed (closedPowerCommutator p X : Set X) := isClosed_closedPowerCommutator p X
  obtain ⟨A, hA⟩ :=
    exists_scalarTargetFirstLayerEquiv p hp h J χ hχσ hχτ hh q β eC Φ hΦ hMark
  let : Finite (powerCommutatorQuotient p X) := Finite.of_injective A A.injective
  let : DiscreteTopology (powerCommutatorQuotient p X) := Finite.instDiscreteTopology
  let f : powerCommutatorQuotient p X →ₜ* V :=
    ⟨(A.trans (scalarFirstCoordinatesPi p ν)).toMonoidHom, continuous_of_discreteTopology⟩
  let r := f.comp (powerCommutatorQuotientMk p X)
  have hr : Function.Surjective r := (scalarFirstCoordinatesPi p ν).surjective.comp
    (A.surjective.comp (powerCommutatorQuotientMk_surjective p X))
  have hKer : r.toMonoidHom.ker = closedPowerCommutator p X := by
    rw [← ker_powerCommutatorQuotientMk, ← MonoidHom.ker_comp_of_injective
      (powerCommutatorQuotientMk p X).toMonoidHom f.toMonoidHom
      ((scalarFirstCoordinatesPi p ν).injective.comp A.injective)]
    rfl
  obtain ⟨tr, htr, hFormula⟩ :=
    exists_injective_modelH2Trace_on_tamePreimage p hp h J s hs χ hχσ hχτ hh
  refine ⟨r, tr, hr, hKer, htr, ?_, hFormula, ?_⟩
  · intro x
    exact congrArg (scalarFirstCoordinatesPi p ν) (hA x)
  · exact exists_classTwoCoordinatePresentation r hr hKer tr htr

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open scoped commutatorElement IsMulCommutative

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The full presentation supplies its own first quotient and faithful integral
trace, retaining the character equivalence used to construct that first quotient.
The second quotient retains the original Frobenius and every conjugate
of every wild generator, with its actual cup and Bockstein relation and the
actions of all ambient elements through the same full tame marking. -/
theorem exists_integralSecondLayerPresentation [Fintype Δ]
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    {d : ℕ} (κ : Fin d ≃ Option (Option (Fin n × Δ))) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let : CompactSpace X :=
      isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
    let V := Multiplicative (Fin d → R)
    let moduleFirst : Module R (Fin d → R) := inferInstance
    let : Module R (Additive V) := moduleFirst
    let qF := fromRelativeFree p f n depth g β a b
    let πF := (π).comp qF
    let U := (markedPreimage πF J).toSubgroup
    let jF : U →ₜ* X := markedRestriction (πE := πF) (πG := π) qF rfl J
    ∃ (u : X) (x : Fin (n + 1) → X)
      (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R))) (r : X →ₜ* V)
      (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R),
      u.val = tameSection p f n depth g β a b
        (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k) ∧
      (∀ i, (x i).val = generator p f n depth g β a b (.inr i)) ∧
      (∀ c : H, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
        fun i δ => c (Additive.ofMul
          (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ))))) ∧
      Function.Surjective r ∧ r.toMonoidHom.ker = closedPowerCommutator (p ^ depth) X ∧
      Function.Injective tr ∧
      r u = finiteClassTwoBasis (κ.symm none) ∧
      r (x 0) = finiteClassTwoBasis (κ.symm (some none)) ∧
      (∀ (i : Fin n) (δ : Δ),
        r (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)) =
          finiteClassTwoBasis (κ.symm (some (some (i, δ))))) ∧
      (∀ (z : trivialZModPCocyclesLifted (p ^ depth) X 2)
        (l : U →ₜ* H2CocycleExtension z) (hl : (H2CocycleExtension.projection z).comp l = jF),
        tr (ContinuousCohomology.π (trivialZModPLifted (p ^ depth) X) 2 z) =
          modelCharacterTrace χ (relatorKernelEvaluation p f n depth hf g β a b J
            (p ^ depth) reps (invariantKernelCharacterOfLift jF z l hl))) ∧
      ∃ C : Module.Dual R (Fin d → R) ≃ₗ[R] H,
        (∀ (l : Module.Dual R (Fin d → R)) (z : X),
          C l (Additive.ofMul z) = l (r z).toAdd) ∧
      let P := Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
      let c (i : Fin d) := continuousH1ZModRestriction (p := p ^ depth) r
        (finiteCoordinateCharacter i)
      let rel : (Fin d ⊕ P) → R :=
        Sum.elim (fun i => tr (integralBockstein Q (c i)))
          (fun t => tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (c t.val.1)
            (c t.val.2)))
      let N := (LowerQCentral.term (G := X) (p ^ depth) 2).topologicalClosure
      let : N.Normal := Subgroup.is_normal_topologicalClosure _
      let j := ProCGroups.ContinuousMonoidHom.quotientMk N
      ∃ (q : X ⧸ N →ₜ* V) (y : Fin d → X ⧸ N)
        (e : (((Fin d ⊕ P) → R) ⧸ Submodule.span R {rel}) ≃+
          Additive q.toMonoidHom.ker),
        q.comp j = r ∧ (∀ i, q (y i) = finiteClassTwoBasis i) ∧
        (∀ i, (e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul.val =
          y i ^ (p ^ depth)) ∧
        (∀ t : P, (e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul.val =
          ⁅y t.val.1, y t.val.2⁆) ∧
        let B := q.toMonoidHom.ker
        ∃ hc : IsMulCommutative B,
          let : IsMulCommutative B := hc
          ∃ hB : ∀ z : B, z ^ (p ^ depth) = 1,
            let : Module R (Additive B) := AddCommGroup.zmodModule (fun z => hB z.toMul)
            ∃ (ρ : Representation R Δ (Additive V)) (σ : Representation R Δ (Additive B))
              (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
              (L : ((Fin d ⊕ P) → R) ≃ₗ[R] (Additive V × ⋀[R]^2 (Additive V))),
              (∀ (t : Carrier p f n depth g β a b) (z : X ⧸ N),
                ρ (quotientProj J (π t)) (Additive.ofMul (q z)) =
                  Additive.ofMul (q (secondLayerAmbientConjugation Q π J t z))) ∧
              (∀ (t : Carrier p f n depth g β a b) (z : Additive B),
                ((σ (quotientProj J (π t))).toFun z).toMul.val =
                  secondLayerAmbientConjugation Q π J t z.toMul.val) ∧
              Function.Surjective θ.toLinearMap.toFun ∧
              (∀ z : X ⧸ N, (θ.toLinearMap.toFun (Additive.ofMul (q z), 0)).toMul.val =
                z ^ (p ^ depth)) ∧
              (∀ z z' : X ⧸ N,
                (θ.toLinearMap.toFun (0, exteriorPower.ιMulti R 2
                  ![Additive.ofMul (q z), Additive.ofMul (q z')])).toMul.val = ⁅z, z'⁆) ∧
              LinearMap.ker θ.toLinearMap = Submodule.span R {L rel} ∧
              (∀ i, L (Pi.single (Sum.inl i) 1) =
                (Additive.ofMul (finiteClassTwoBasis (p := p ^ depth) i), 0)) ∧
              ∀ t : P, L (Pi.single (Sum.inr t) 1) =
                (0, exteriorPower.ιMulti R 2
                  ![Additive.ofMul (finiteClassTwoBasis (p := p ^ depth) t.val.1),
                    Additive.ofMul (finiteClassTwoBasis (p := p ^ depth) t.val.2)]) := by
  classical
  intro Q instCompact V moduleFirst instFirst qF πF U jF
  have suppliedFirst := exists_integralFirstLayerPresentation p f n depth hf g β a b J
    hp hM k hJ reps hReps χ hχσ hχτ hβ κ
  obtain ⟨u, x, E, r, hu, hx, hEval, hr, hKer, hU, hX₀, hXi, C, hDual⟩ := suppliedFirst
  have suppliedTrace :=
    exists_injective_modelH2_primePower_trace_on_tamePreimage p hp f n depth depth hf
      le_rfl g β a b J reps hReps χ hχσ hχτ hβ
  obtain ⟨tr, htr, hFormula⟩ := suppliedTrace
  refine ⟨u, x, E, r, tr, hu, hx, hEval, hr, hKer, htr, hU, hX₀, hXi,
    hFormula, C, hDual, ?_⟩
  exact exists_integralSecondLayerCanonicalPresentation (d := d) Q π J
    (tameProjection_surjective p f n depth g β a b hf)
    (((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)).pow) r hr hKer tr htr

end JannsenWingberg.FiniteExtensionModel
