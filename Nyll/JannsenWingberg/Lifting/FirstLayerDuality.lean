/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction
public import Nyll.JannsenWingberg.Lifting.ClassTwoCoordinatePresentation
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.ProCGroups.ProP.H1PowerCommutator
public import Nyll.ProCGroups.ProP.PowerCommutatorUniversal
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Abelian.ProfiniteBidual
public import Nyll.GaloisCohomology.ProfiniteIntegers.ZModCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Dualizing a first-layer comparison on continuous characters -/

public section
noncomputable section

namespace JannsenWingberg

open ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

private def h1Evaluation (p : ℕ) {G : Type*} [Group G] [TopologicalSpace G] (x : G) :
    ContinuousH1ZMod (p := p) (G := G) →ₗ[ZMod p] ZMod p :=
  ({ toFun := fun a => a (Additive.ofMul x), map_zero' := rfl, map_add' := fun _ _ => rfl } :
    ContinuousH1ZMod (p := p) (G := G) →+ ZMod p).toZModLinearMap p

/-- A finite coordinate chart on the actual continuous character module constructs
the first quotient map. Its coordinates are the evaluations of the same chart's
basis characters, and its character pullback is a linear equivalence. -/
theorem exists_integralFirstLayer_dualMap (Q : ℕ+)
    {ι : Type*} [Finite ι] {G : Type*} [Group G] [TopologicalSpace G]
    (e : ContinuousH1ZMod (p := (Q : ℕ)) (G := G) ≃ₗ[ZMod (Q : ℕ)]
      (ι → ZMod (Q : ℕ))) :
    ∃ r : G →ₜ* Multiplicative (ι → ZMod (Q : ℕ)), Function.Surjective r ∧
      (∀ (i : ι) (x : G), (r x).toAdd i =
        e.symm (Pi.basisFun (ZMod (Q : ℕ)) ι i) (Additive.ofMul x)) ∧
      ∃ c : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ)) ≃ₗ[ZMod (Q : ℕ)]
          ContinuousH1ZMod (p := (Q : ℕ)) (G := G),
        ∀ (l : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ))) (x : G),
          c l (Additive.ofMul x) = l (r x).toAdd := by
  classical
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  let R := ZMod (Q : ℕ)
  let M := ι → R
  let : Module.Finite R M := Module.Finite.of_finite
  let b : Module.Basis ι R M := Pi.basisFun R ι
  let c : Module.Dual R M ≃ₗ[R] ContinuousH1ZMod (p := (Q : ℕ)) (G := G) :=
    b.toDualEquiv.symm.trans e.symm
  let v (x : G) : M := (Module.evalEquiv R M).symm
    ((h1Evaluation (Q : ℕ) x).comp c.toLinearMap)
  have hv (x : G) (l : Module.Dual R M) :
      l (v x) = c l (Additive.ofMul x) :=
    Module.apply_evalEquiv_symm_apply R M l _
  have h1 : v 1 = 0 := by
    apply (Module.evalEquiv R M).injective
    ext l
    change l (v 1) = l 0
    rw [hv, map_zero]
    exact map_zero (c l)
  have hMul (x y : G) : v (x * y) = v x + v y := by
    apply (Module.evalEquiv R M).injective
    ext l
    change l (v (x * y)) = l (v x + v y)
    rw [map_add, hv, hv, hv]
    exact map_add (c l) (Additive.ofMul x) (Additive.ofMul y)
  have hPoint (l : Module.Dual R M) : Continuous (fun x : G => l (v x)) :=
    (c l).continuous_toFun.congr (fun x => (hv x l).symm)
  have hvCont : Continuous v := continuous_pi fun i => hPoint (LinearMap.proj i)
  let a : Additive G →+ M :=
    { toFun := fun x => v x.toMul
      map_zero' := h1
      map_add' := hMul }
  let r : G →ₜ* Multiplicative M := ⟨a.toMultiplicative, hvCont⟩
  have hProj (i : ι) : b.toDualEquiv (b i) = (LinearMap.proj i : Module.Dual R M) := by
    apply LinearMap.ext
    intro z
    change b.toDual (b i) z = z i
    exact (b.toDual_apply_right i z).trans (Pi.basisFun_repr R ι z i)
  have hcProj (i : ι) : c (LinearMap.proj i) = e.symm (b i) := by
    change e.symm (b.toDualEquiv.symm (LinearMap.proj i)) = e.symm (b i)
    rw [← hProj, b.toDualEquiv.symm_apply_apply]
  refine ⟨r, ?_, ?_, c, fun l x => (hv x l).symm⟩
  · intro y
    let W := AddSubgroup.toZModSubmodule (Q : ℕ) a.range
    by_contra hNo
    have hY : y.toAdd ∉ W := by
      rintro ⟨x, hx⟩
      exact hNo ⟨x.toMul, hx⟩
    have hq : W.mkQ y.toAdd ≠ 0 :=
      fun hz => hY ((Submodule.Quotient.mk_eq_zero W).mp hz)
    let : Finite (M ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
    obtain ⟨lbar, hlbar⟩ := exists_finiteZMod_dual_ne_zero (Q : ℕ) hq
    let l : Module.Dual R M := lbar.comp W.mkQ
    have hc : c l = 0 := by
      ext x
      have hz : W.mkQ (v x.toMul) = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr ⟨x, rfl⟩
      exact (hv x.toMul l).symm.trans ((congrArg lbar hz).trans (map_zero lbar))
    have hl : l = 0 := c.injective (hc.trans (map_zero c).symm)
    exact hlbar (DFunLike.congr_fun hl y.toAdd)
  · intro i x
    change (LinearMap.proj i : Module.Dual R M) (v x) = e.symm (b i) (Additive.ofMul x)
    rw [hv, hcProj]

/-- Transport the same finite indexed first map through an equivalence of actual
continuous character modules. Its retained dual chart is exactly the original
chart followed by the given equivalence. Every marked evaluation identity then
becomes equality with the original model point in the same indexed coordinates. -/
theorem exists_integralFirstLayer_dualMap_of_h1Equiv (Q : ℕ+)
    {ι : Type*} [Finite ι] {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (r : H →ₜ* Multiplicative (ι → ZMod (Q : ℕ)))
    (c : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ)) ≃ₗ[ZMod (Q : ℕ)]
      ContinuousH1ZMod (p := (Q : ℕ)) (G := H))
    (hc : ∀ (l : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ))) (y : H),
      c l (Additive.ofMul y) = l (r y).toAdd)
    (e : ContinuousH1ZMod (p := (Q : ℕ)) (G := H) ≃ₗ[ZMod (Q : ℕ)]
      ContinuousH1ZMod (p := (Q : ℕ)) (G := G)) :
    ∃ f : G →ₜ* Multiplicative (ι → ZMod (Q : ℕ)), Function.Surjective f ∧
      (∀ (l : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ))) (x : G),
        e (c l) (Additive.ofMul x) = l (f x).toAdd) ∧
      ∀ (x : G) (y : H),
        (∀ a : ContinuousH1ZMod (p := (Q : ℕ)) (G := H),
          e a (Additive.ofMul x) = a (Additive.ofMul y)) → f x = r y := by
  classical
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  let R := ZMod (Q : ℕ)
  let M := ι → R
  let : Module.Finite R M := Module.Finite.of_finite
  let b : Module.Basis ι R M := Pi.basisFun R ι
  let C := c.trans e
  let E := C.symm.trans b.toDualEquiv.symm
  obtain ⟨f, hSurj, hCoordinates, D, hD⟩ := exists_integralFirstLayer_dualMap Q E
  have hDC : D = C := by
    apply LinearEquiv.toLinearMap_injective
    apply b.dualBasis.ext
    intro i
    apply ContinuousAddMonoidHom.ext
    intro x
    change D (b.toDualEquiv (b i)) (Additive.ofMul x.toMul) =
      C (b.toDualEquiv (b i)) (Additive.ofMul x.toMul)
    rw [hD]
    calc
      b.toDualEquiv (b i) (f x.toMul).toAdd = (f x.toMul).toAdd i :=
        (b.toDual_apply_right i (f x.toMul).toAdd).trans
          (Pi.basisFun_repr R ι (f x.toMul).toAdd i)
      _ = E.symm (b i) (Additive.ofMul x.toMul) := hCoordinates i x.toMul
      _ = C (b.toDualEquiv (b i)) x := rfl
  have hDual (l : Module.Dual R M) (x : G) :
      e (c l) (Additive.ofMul x) = l (f x).toAdd := by
    change C l (Additive.ofMul x) = l (f x).toAdd
    rw [← hDC]
    exact hD l x
  refine ⟨f, hSurj, hDual, ?_⟩
  intro x y hPoint
  apply Multiplicative.toAdd.injective
  apply (Module.evalEquiv R M).injective
  ext l
  change l (f x).toAdd = l (r y).toAdd
  exact (hDual l x).symm.trans ((hPoint (c l)).trans (hc l y))

section IntegralKernel

open scoped IsMulCommutative

/-- The same first map has precisely the closed power--commutator kernel.
The actual profinite quotient is separated by its circle characters, whose
bounded exponent puts their values in the original cyclic coefficient group. -/
theorem integralFirstLayer_ker_eq_closedPowerCommutator (Q : ℕ+)
    {ι : Type*} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (r : G →ₜ* Multiplicative (ι → ZMod (Q : ℕ)))
    (c : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ)) ≃ₗ[ZMod (Q : ℕ)]
      ContinuousH1ZMod (p := (Q : ℕ)) (G := G))
    (hc : ∀ (l : Module.Dual (ZMod (Q : ℕ)) (ι → ZMod (Q : ℕ))) (x : G),
      c l (Additive.ofMul x) = l (r x).toAdd) :
    r.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) G := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  refine le_antisymm ?_ ?_
  · intro x hx
    change r x = 1 at hx
    have hZero (a : ContinuousH1ZMod (p := (Q : ℕ)) (G := G)) :
        a (Additive.ofMul x) = 0 := by
      obtain ⟨l, rfl⟩ := c.surjective a
      rw [hc, hx]
      exact map_zero l
    let A := powerCommutatorQuotient (Q : ℕ) G
    let : (closedPowerCommutator (Q : ℕ) G).Normal :=
      closedPowerCommutator_normal (Q : ℕ) G
    let hClosed : IsClosed (closedPowerCommutator (Q : ℕ) G : Set G) :=
      isClosed_closedPowerCommutator (Q : ℕ) G
    let : IsClosed (closedPowerCommutator (Q : ℕ) G : Set G) := hClosed
    let : TotallyDisconnectedSpace A :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
        (closedPowerCommutator (Q : ℕ) G) hClosed
    let : IsMulCommutative A := powerCommutatorQuotient_isMulCommutative (Q : ℕ) G
    let hCircle : Multiplicative UnitAddCircle ≃ₜ Circle :=
      AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    have hCircle_apply (a : Multiplicative UnitAddCircle) :
        hCircle a = AddCircle.toCircle a.toAdd :=
      AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0) a.toAdd
    let eCircle : Multiplicative UnitAddCircle ≃ₜ* Circle :=
      ContinuousMulEquiv.mk' hCircle (fun a b => by
        calc
          hCircle (a * b) = AddCircle.toCircle (a.toAdd + b.toAdd) := hCircle_apply (a * b)
          _ = AddCircle.toCircle a.toAdd * AddCircle.toCircle b.toAdd :=
            AddCircle.toCircle_add a.toAdd b.toAdd
          _ = hCircle a * hCircle b :=
            congrArg₂ (fun u v : Circle => u * v) (hCircle_apply a).symm
              (hCircle_apply b).symm)
    have hq : powerCommutatorQuotientMk (Q : ℕ) G x = 1 := by
      apply ProCGroups.Duality.profinite_bidualEvaluation_injective (G := A)
      apply PontryaginDual.ext
      intro χ
      change χ (powerCommutatorQuotientMk (Q : ℕ) G x) = χ 1
      rw [map_one]
      let f : A →ₜ* Multiplicative UnitAddCircle :=
        (ContinuousMonoidHom.ofClass eCircle.symm).comp χ
      have hf (a : A) : (Q : ℕ) • (f a).toAdd = 0 := by
        change f a ^ (Q : ℕ) = 1
        rw [← map_pow, powerCommutatorQuotient_pow_eq_one (Q : ℕ) G, map_one]
      obtain ⟨ψ, hψ⟩ := ZMod.exists_continuous_zmod_character (Q : ℕ) f hf
      have hψx : (ψ (powerCommutatorQuotientMk (Q : ℕ) G x)).toAdd = 0 :=
        hZero (h1OfCharacter (ψ.comp (powerCommutatorQuotientMk (Q : ℕ) G)))
      have hfx : f (powerCommutatorQuotientMk (Q : ℕ) G x) = 1 := by
        change (f (powerCommutatorQuotientMk (Q : ℕ) G x)).toAdd = 0
        rw [← hψ, hψx, map_zero]
      apply eCircle.symm.injective
      change f (powerCommutatorQuotientMk (Q : ℕ) G x) = eCircle.symm 1
      exact hfx.trans (map_one eCircle.symm).symm
    have hmem : x ∈ (powerCommutatorQuotientMk (Q : ℕ) G).ker := hq
    rw [ker_powerCommutatorQuotientMk] at hmem
    exact hmem
  · intro x hx
    change r x = 1
    apply Multiplicative.toAdd.injective
    funext i
    change (r x).toAdd i = 0
    have hχ := closedPowerCommutator_le_character_ker
      (characterOfH1 (c (LinearMap.proj i))) hx
    change c (LinearMap.proj i) (Additive.ofMul x) = 0 at hχ
    exact (hc (LinearMap.proj i) x).symm.trans hχ

end IntegralKernel

namespace Model

variable (p : ℕ)
variable {Δ : Type*} [Finite Δ]

local notation "R" => ZMod p
local notation "M" => R × (R × (Δ → R))

/-- Read the two scalar coordinates and the regular coordinate additively. -/
@[expose] def scalarFirstAdditiveCoordinates (a : ScalarFirstCoordinates p Δ) : M :=
  (a.1.toAdd, a.2.toAdd)

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- A linear functional on the first coordinates gives a continuous character
by pullback along the actual first-layer map. -/
@[expose] def scalarFirstLayerCharacter (r : H →ₜ* ScalarFirstCoordinates p Δ) :
    Module.Dual R M →ₗ[R] ContinuousH1ZMod (p := p) (G := H) := by
  let f (l : Module.Dual R M) : ContinuousH1ZMod (p := p) (G := H) :=
    ⟨l.toAddMonoidHom.comp r.toMonoidHom.toAdditive,
      (continuous_of_discreteTopology (f := fun a : M => l a)).comp r.continuous_toFun⟩
  exact ({ toFun := f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    Module.Dual R M →+ ContinuousH1ZMod (p := p) (G := H)).toZModLinearMap p

/-- The pulled-back character evaluates its functional on the coordinates of the element. -/
theorem scalarFirstLayerCharacter_apply (r : H →ₜ* ScalarFirstCoordinates p Δ)
    (l : Module.Dual R M) (x : H) :
    scalarFirstLayerCharacter p r l (Additive.ofMul x) =
      l (scalarFirstAdditiveCoordinates p (r x)) :=
  rfl

/-- At every positive cyclic coefficient, a linear equivalence on characters
dualizes to a surjective continuous map to the actual model first coordinates.
The specified pairing is retained on every element; surjectivity uses finite
cyclic dual separation on the actual quotient by the image. -/
theorem exists_scalarFirstLayer_dualMap [NeZero p]
    (r : H →ₜ* ScalarFirstCoordinates p Δ) (hr : Function.Surjective r)
    (e : ContinuousH1ZMod (p := p) (G := H) ≃ₗ[R] ContinuousH1ZMod (p := p) (G := G)) :
    ∃ f : G →ₜ* ScalarFirstCoordinates p Δ, Function.Surjective f ∧
      ∀ (l : Module.Dual R M) (x : G),
        l (scalarFirstAdditiveCoordinates p (f x)) =
          e (scalarFirstLayerCharacter p r l) (Additive.ofMul x) := by
  let : Module.Finite R M := Module.Finite.of_finite
  let v (x : G) : M := (Module.evalEquiv R M).symm
    ((h1Evaluation p x).comp (e.toLinearMap.comp (scalarFirstLayerCharacter p r)))
  have hv (x : G) (l : Module.Dual R M) :
      l (v x) = e (scalarFirstLayerCharacter p r l) (Additive.ofMul x) :=
    Module.apply_evalEquiv_symm_apply R M l _
  have h1 : v 1 = 0 := by
    apply (Module.evalEquiv R M).injective
    ext l
    change l (v 1) = l 0
    rw [hv, map_zero]
    exact map_zero (e (scalarFirstLayerCharacter p r l))
  have hMul (x y : G) : v (x * y) = v x + v y := by
    apply (Module.evalEquiv R M).injective
    ext l
    change l (v (x * y)) = l (v x + v y)
    rw [map_add, hv, hv, hv]
    exact map_add (e (scalarFirstLayerCharacter p r l)) (Additive.ofMul x) (Additive.ofMul y)
  have hPoint (l : Module.Dual R M) : Continuous (fun x : G => l (v x)) :=
    (e (scalarFirstLayerCharacter p r l)).continuous_toFun.congr (fun x => (hv x l).symm)
  let unram : Module.Dual R M := LinearMap.fst R R (R × (Δ → R))
  let wild : M →ₗ[R] (R × (Δ → R)) := LinearMap.snd R R (R × (Δ → R))
  let cyc : Module.Dual R M := (LinearMap.fst R R (Δ → R)).comp wild
  let reg : M →ₗ[R] (Δ → R) := (LinearMap.snd R R (Δ → R)).comp wild
  have hvCont : Continuous v := (hPoint unram).prodMk ((hPoint cyc).prodMk
    (continuous_pi fun i => hPoint ((LinearMap.proj i).comp reg)))
  let a : Additive G →+ M :=
    { toFun := fun x => v x.toMul
      map_zero' := h1
      map_add' := hMul }
  let f : G →ₜ* ScalarFirstCoordinates p Δ := ⟨a.toMultiplicative, hvCont⟩
  refine ⟨f, ?_, fun l x => hv x l⟩
  intro y
  let z := scalarFirstAdditiveCoordinates p y
  let W := AddSubgroup.toZModSubmodule p a.range
  by_contra hNo
  have hZ : z ∉ W := by
    rintro ⟨x, hx⟩
    exact hNo ⟨x.toMul, hx⟩
  have hq : W.mkQ z ≠ 0 :=
    fun hz => hZ ((Submodule.Quotient.mk_eq_zero W).mp hz)
  let : Finite (M ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  obtain ⟨lbar, hlbar⟩ := exists_finiteZMod_dual_ne_zero p hq
  let l : Module.Dual R M := lbar.comp W.mkQ
  have he : e (scalarFirstLayerCharacter p r l) = 0 := by
    ext x
    have hz : W.mkQ (v x.toMul) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr ⟨x, rfl⟩
    exact (hv x.toMul l).symm.trans ((congrArg lbar hz).trans (map_zero lbar))
  have hl : scalarFirstLayerCharacter p r l = 0 := e.injective (he.trans (map_zero e).symm)
  obtain ⟨x, hx⟩ := hr y
  have hlx := DFunLike.congr_fun hl (Additive.ofMul x)
  rw [scalarFirstLayerCharacter_apply, hx] at hlx
  exact hlbar hlx

/-- The actual indexed first quotient and its closed power--commutator kernel
construct the scalar reduction factor. The same character equivalence transports
this factor to the source, retaining both choices of regular indexing. -/
theorem integralFirstLayer_scalarReduction_naturality
    [NeZero p] [IsTopologicalGroup H] {ι : Type*}
    (rH : H →ₜ* Multiplicative (ι → R))
    (hrH : Function.Surjective rH)
    (hKerH : rH.toMonoidHom.ker = closedPowerCommutator p H)
    (rG : G →ₜ* Multiplicative (ι → R))
    (c : Module.Dual R (ι → R) ≃ₗ[R] ContinuousH1ZMod (p := p) (G := H))
    (hcH : ∀ (l : Module.Dual R (ι → R)) (y : H),
      c l (Additive.ofMul y) = l (rH y).toAdd)
    (e : ContinuousH1ZMod (p := p) (G := H) ≃ₗ[R] ContinuousH1ZMod (p := p) (G := G))
    (hcG : ∀ (l : Module.Dual R (ι → R)) (x : G),
      e (c l) (Additive.ofMul x) = l (rG x).toAdd)
    (sH : H →ₜ* ScalarFirstCoordinates p Δ)
    (sG : G →ₜ* ScalarFirstCoordinates p Δ)
    (hsG : ∀ (l : Module.Dual R M) (x : G),
      l (scalarFirstAdditiveCoordinates p (sG x)) =
        e (scalarFirstLayerCharacter p sH l) (Additive.ofMul x)) :
    ∃ L : (ι → R) →ₗ[R] M,
      (∀ y : H, scalarFirstAdditiveCoordinates p (sH y) = L (rH y).toAdd) ∧
      ∀ x : G, scalarFirstAdditiveCoordinates p (sG x) = L (rG x).toAdd := by
  let : (closedPowerCommutator p H).Normal := closedPowerCommutator_normal p H
  let eH : powerCommutatorQuotient p H ≃* Multiplicative (ι → R) :=
    (QuotientGroup.quotientMulEquivOfEq hKerH.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective rH.toMonoidHom hrH)
  have heH (y : H) : eH (powerCommutatorQuotientMk p H y) = rH y := rfl
  have hPow (z : ScalarFirstCoordinates p Δ) : z ^ p = 1 := by
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd
        (ZModModule.char_nsmul_eq_zero (n := p) z.1.toAdd)
    · apply Multiplicative.toAdd.injective
      apply Prod.ext
      · exact ZModModule.char_nsmul_eq_zero (n := p) z.2.toAdd.1
      · funext i
        exact ZModModule.char_nsmul_eq_zero (n := p) (z.2.toAdd.2 i)
  let B := powerCommutatorQuotientLift sH hPow
  let m : Multiplicative (ι → R) →* ScalarFirstCoordinates p Δ :=
    B.toMonoidHom.comp eH.symm.toMonoidHom
  let mAdd : (ι → R) →+ M := m.toAdditive
  let L : (ι → R) →ₗ[R] M := mAdd.toZModLinearMap p
  have hL (y : H) : scalarFirstAdditiveCoordinates p (sH y) = L (rH y).toAdd := by
    calc
      scalarFirstAdditiveCoordinates p (sH y) =
          scalarFirstAdditiveCoordinates p (B (powerCommutatorQuotientMk p H y)) :=
        congrArg (scalarFirstAdditiveCoordinates p)
          (powerCommutatorQuotientLift_apply_mk sH hPow y).symm
      _ = scalarFirstAdditiveCoordinates p (B (eH.symm (rH y))) :=
        congrArg (fun v => scalarFirstAdditiveCoordinates p (B v))
          ((eH.symm_apply_apply (powerCommutatorQuotientMk p H y)).symm.trans
            (congrArg eH.symm (heH y)))
      _ = L (rH y).toAdd := rfl
  refine ⟨L, hL, ?_⟩
  let : Module.Finite R M := Module.Finite.of_finite
  intro x
  apply (Module.evalEquiv R M).injective
  ext l
  change l (scalarFirstAdditiveCoordinates p (sG x)) = l (L (rG x).toAdd)
  rw [hsG]
  have hChar : scalarFirstLayerCharacter p sH l = c (l.comp L) := by
    apply ContinuousAddMonoidHom.ext
    intro y
    change scalarFirstLayerCharacter p sH l (Additive.ofMul y.toMul) = _
    rw [scalarFirstLayerCharacter_apply, hL]
    exact (hcH (l.comp L) y.toMul).symm
  rw [hChar]
  exact hcG (l.comp L) x

end Model

end JannsenWingberg
