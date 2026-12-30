/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PerfectCup
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveRootKummerCoefficient
public import Nyll.GaloisCohomology.Topology.HomogeneousContinuousCochainsFunctor
public import Nyll.GaloisCohomology.Topology.ContinuousCohomologyRepresentatives
public import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteRepresentative

/-! # The actual cup trace at an arbitrary positive cyclic exponent -/

public section

open CategoryTheory CategoryTheory.Limits ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTheory.Brauer ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] continuousH1ZModModule

variable (K : Type u) [Field K] (n : ℕ+)

local notation "q" => (n : ℕ)
local notation "Γ" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := q) (G := Γ)
local notation "Z" => trivialIntegralZModPLifted q Γ
local notation "Mu" => separableMuTopRep K q

private theorem integralCup_representative (a b : H) :
    ∃ z : cocycles Z 2,
      (∀ g h k : Γ, ((homogeneousCochains Z).iCycles 2 z).val g h k =
        ULift.up (a (Additive.ofMul (g⁻¹ * h)) * b (Additive.ofMul (h⁻¹ * k)))) ∧
      modPIntegralH2AddEquiv q Γ (continuousH1CupProductLifted (p := q) (G := Γ) a b) =
        π Z 2 z := by
  obtain ⟨z, hz, hc⟩ := modPIntegralH2AddEquiv_exists_representative q Γ
    (continuousH1CupHomogeneousTwoCocycleLifted a b)
  refine ⟨z, fun g h k => ?_, hc⟩
  rw [hz, iCycles_continuousH1CupHomogeneousTwoCocycleLifted]
  exact continuousH1CupHomogeneousTwoCochainLifted_apply a b g h k

private theorem integralCharacter_increment (a : H) (g h : Γ) :
    ((homogeneousCochains Z).iCycles 1 (characterCrossedHom a).toCocycle).val g h =
      ULift.up (a (Additive.ofMul (g⁻¹ * h))) := by
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.homogeneous_apply]
  apply ULift.ext
  change a (Additive.ofMul h) - a (Additive.ofMul g) =
    a (-(Additive.ofMul g) + Additive.ofMul h)
  rw [map_add, map_neg, neg_add_eq_sub]

private theorem integralCoefficient_mul
    (φ : TopRep.res (ContinuousMonoidHom.id Γ) Z ⟶ Mu) (r s : ZMod q) :
    φ (ULift.up (r * s)) = kummerScalarPairing K q (ULift.up r) (φ (ULift.up s)) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective r
  rw [kummerScalarPairing_intCast]
  let f : ULift.{u} (ZMod q) →ₗ[ℤ] Mu := φ.hom.toLinearMap
  change f (ULift.up ((m : ZMod q) * s)) = m • f (ULift.up s)
  rw [← map_zsmul f]
  apply congrArg f
  apply ULift.ext
  change (m : ZMod q) * s = m • s
  rw [zsmul_eq_mul]

private theorem integralCup_map_cocycle
    (φ : TopRep.res (ContinuousMonoidHom.id Γ) Z ⟶ Mu)
    (a b : H) (z : cocycles Z 2)
    (hz : ∀ g h k : Γ, ((homogeneousCochains Z).iCycles 2 z).val g h k =
      ULift.up (a (Additive.ofMul (g⁻¹ * h)) * b (Additive.ofMul (h⁻¹ * k)))) :
    let idG := ContinuousMonoidHom.id Γ
    cocyclesMap idG φ 2 z =
      cupOneOneCocycle (kummerScalarPairing K q) (kummerScalarPairing_continuous K q)
        (kummerScalarPairing_equivariant K q) (characterCrossedHom a).toCocycle
        (cocyclesMap idG φ 1 (characterCrossedHom b).toCocycle) := by
  intro idG
  apply cochain_cocycle_injective Mu 2
  apply Subtype.ext
  ext g h j
  rw [mappedRelativeCocycle_apply, iCycles_cupOneOneCocycle, cupOneOneCochain_apply]
  change φ (((homogeneousCochains Z).iCycles 2 z).val g h j) =
    kummerScalarPairing K q
      (((homogeneousCochains Z).iCycles 1 (characterCrossedHom a).toCocycle).val g h)
      (((homogeneousCochains Mu).iCycles 1
        (cocyclesMap idG φ 1 (characterCrossedHom b).toCocycle)).val h j)
  rw [hz, integralCharacter_increment, mapped_integralCharacterCocycle_value]
  exact integralCoefficient_mul K n φ _ _

private theorem integralCup_map_class
    (φ : TopRep.res (ContinuousMonoidHom.id Γ) Z ⟶ Mu)
    (a b : H) (z : cocycles Z 2)
    (hz : ∀ g h k : Γ, ((homogeneousCochains Z).iCycles 2 z).val g h k =
      ULift.up (a (Additive.ofMul (g⁻¹ * h)) * b (Additive.ofMul (h⁻¹ * k)))) :
    let idG := ContinuousMonoidHom.id Γ
    ContinuousCohomology.map idG φ 2 (π Z 2 z) =
      cupOneOne (kummerScalarPairing K q) (kummerScalarPairing_continuous K q)
        (kummerScalarPairing_equivariant K q) (integralCharacterClass a)
        (ContinuousCohomology.map idG φ 1 (integralCharacterClass b)) := by
  intro idG
  let k := kummerScalarPairing K q
  let hk := kummerScalarPairing_continuous K q
  let he := kummerScalarPairing_equivariant K q
  let x : cocycles Z 1 := (characterCrossedHom a).toCocycle
  let y : cocycles Z 1 := (characterCrossedHom b).toCocycle
  let y' := cocyclesMap idG φ 1 y
  calc
    _ = π Mu 2 (cocyclesMap idG φ 2 z) := integralCoefficient_map_π φ 2 z
    _ = π Mu 2 (cupOneOneCocycle k hk he x y') :=
      congrArg (π Mu 2) (integralCup_map_cocycle K n φ a b z hz)
    _ = cupOneOne k hk he (π Z 1 x) (π Mu 1 y') := (cupOneOne_π k hk he x y').symm
    _ = _ := congrArg (cupOneOne k hk he (π Z 1 x))
      (integralCoefficient_map_π φ 1 y).symm

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The same chosen primitive root identifies the actual integral cyclic H2
with the Kummer coefficient before taking its original local invariant. -/
noncomputable def integralH2TraceAtPrimitiveRoot (hn : (q : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    continuousCohomologyZModPLifted q Γ 2 ≃+ ZMod q := by
  let F := homogeneousContinuousCochainsFunctorOver ℤ Γ ⋙
    HomologicalComplex.homologyFunctor (TopModuleCat.{u} ℤ) (ComplexShape.up ℕ) 2 ⋙
      forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ) ⋙
        forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let e := (F.mapIso (primitiveRootKummerTrivialIso K n hζ)).addCommGroupIsoToAddEquiv
  exact (modPIntegralH2AddEquiv q Γ).trans (e.trans (localKummerTrace K n hn))

/-- The actual character cup and the actual Kummer pairing agree under the
trace defined by the specified primitive root, at every positive exponent. -/
theorem integralH2TraceAtPrimitiveRoot_cup_eq_kummerPairing (hn : (q : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ q) (a b : H) :
    integralH2TraceAtPrimitiveRoot K n hn hζ
      (continuousH1CupProductLifted (p := q) (G := Γ) a b) =
      primeCharacterKummerPairing K n hn (integralCharacterClass a)
        (ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
          (primitiveRootKummerTrivialIso K n hζ).hom 1 (integralCharacterClass b)) := by
  let φ := (primitiveRootKummerTrivialIso K n hζ).hom
  let idG := ContinuousMonoidHom.id Γ
  let tr := localKummerTrace K n hn
  obtain ⟨z, hz, hc⟩ := integralCup_representative K n a b
  change tr (ContinuousCohomology.map idG φ 2
      (modPIntegralH2AddEquiv q Γ (continuousH1CupProductLifted (p := q) (G := Γ) a b))) = _
  rw [hc]
  exact congrArg tr (integralCup_map_class K n φ a b z hz)

end
end JannsenWingberg.Arithmetic
