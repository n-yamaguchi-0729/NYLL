/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePrimeTarget
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTateTrivialEndpoints

/-! # The local Tate pairings for prime-square coefficients with a p-group action image -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology
open ContRepresentation ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

universe u

private theorem isPGroup_actionImage_of_injective {G : Type u} [Group G]
    {A B : TopRep.{u} ℤ G} (f : A ⟶ B) (hf : Function.Injective f) {p : ℕ}
    (hB : let _ : Module ℤ B := B.hV2; IsPGroup p B.ρ.toRepresentation.asGroupHom.range) :
    let _ : Module ℤ A := A.hV2; IsPGroup p A.ρ.toRepresentation.asGroupHom.range := by
  let : Module ℤ A := A.hV2
  let : Module ℤ B := B.hV2
  change IsPGroup p A.ρ.toRepresentation.asGroupHom.range
  rintro ⟨_, g, rfl⟩
  obtain ⟨j, hj⟩ := hB ⟨B.ρ.toRepresentation.asGroupHom g, ⟨g, rfl⟩⟩
  refine ⟨j, Subtype.ext ?_⟩
  change (A.ρ.toRepresentation.asGroupHom g) ^ p ^ j = 1
  rw [← map_pow]
  apply Units.ext
  apply LinearMap.ext
  intro a
  apply hf
  change f (A.ρ (g ^ p ^ j) a) = f a
  rw [f.hom.isIntertwining]
  have hpow : B.ρ.toRepresentation.asGroupHom (g ^ p ^ j) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val hj
  exact congrArg (fun v : Units (Module.End ℤ B) => (v : Module.End ℤ B) (f a)) hpow

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "H" => _root_.continuousCohomology (k := ℤ) (G := Γabs)

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (p : ℕ) [Fact p.Prime] (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)

local notation "Perfect(" A ")" =>
  (Function.Bijective (localTatePairingZeroAdjoint K n A hn) ∧
    Function.Bijective (localTatePairingOneAdjoint K n A hn) ∧
    Function.Bijective (localTatePairingTwoAdjoint K n A hn))

private theorem localTate_primeLine_of_dvd (hpn : p ∣ (n : ℕ))
    (hpK : (p : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    let T := trivialIntegralZModPLifted p Γabs
    letI : DiscreteTopology T := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
    Perfect(T) := by
  let T := trivialIntegralZModPLifted p Γabs
  let : DiscreteTopology T := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
  have hT (t : T) : p • t = 0 := by
    apply ULift.down_injective
    change p • (t.down : ZMod p) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  let m : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  exact localTatePairingAdjoints_bijective_of_dvd K m n hpn hpK hn T hT
    ⟨localTatePairingZeroAdjoint_bijective_trivialPrime K p hpK,
      localTatePairingOneAdjoint_bijective_trivialPrime K p hpK,
      localTatePairingTwoAdjoint_bijective_trivialPrime K p hpK hζ⟩

/-- Over a local field containing a primitive `p`-th root, the actual local Tate
adjoints are bijective for a finite discrete coefficient killed by `p²` with
`p`-group action image. Both the dual and the trace use the full exponent `p²`. -/
theorem localTatePairingAdjoints_bijective_primeSquare_of_pGroup_image
    (hnp : (n : ℕ) = p ^ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (X : TopRep.{u} ℤ Γabs) [Finite X] [DiscreteTopology X]
    (hX : Continuous (fun gx : Γabs × X => X.ρ gx.1 gx.2))
    (hXn : ∀ x : X, (n : ℕ) • x = 0)
    (hρ : let _ : Module ℤ X := X.hV2; IsPGroup p X.ρ.toRepresentation.asGroupHom.range) :
    Perfect(X) := by
  have hpK : (p : K) ≠ 0 := by
    intro h
    exact hn (by rw [hnp, Nat.cast_pow, h, zero_pow (by decide : 2 ≠ 0)])
  have hpn : p ∣ (n : ℕ) := by
    rw [hnp, pow_two]
    exact dvd_mul_right p p
  have h₃ (Y : TopRep.{u} ℤ Γabs) [Finite Y] [DiscreteTopology Y]
      (hY : Continuous (fun gy : Γabs × Y => Y.ρ gy.1 gy.2)) : ∀ y : H 3 Y, y = 0 :=
    cohomology_eq_zero_of_continuousModuleComplex_isZero Γabs Y 3
      (finiteLocalIntegralH3_isZero K Y hY)
  have hprime := localTatePairingAdjoints_bijective_of_pGroup_image K n hn p hpn
    (fun Y _ _ hY _ => h₃ Y hY) (localTate_primeLine_of_dvd K p n hn hpn hpK hζ)
  let : Module ℤ X := X.hV2
  let W : Submodule ℤ X := LinearMap.ker (p • (LinearMap.id : X →ₗ[ℤ] X))
  have hW (g : Γabs) : W ≤ W.comap (X.ρ g).toLinearMap := by
    intro x hx
    change p • x = 0 at hx
    change p • X.ρ g x = 0
    rw [← map_nsmul, hx, map_zero]
  let A := invariantSubmoduleTopRep ℤ Γabs X W hW
  let : Module ℤ A := A.hV2
  let f : A ⟶ X := invariantSubmoduleInclusion ℤ Γabs X W hW
  let I := LinearMap.range f.hom.toContinuousLinearMap.toLinearMap
  let hI := coefficientMapRange_invariant ℤ Γabs A X f
  let C := invariantCoefficientQuotient ℤ Γabs X I hI
  let S := coefficientRangeShortComplex ℤ Γabs A X f
  let : Finite A := inferInstanceAs (Finite W)
  let : DiscreteTopology A := invariantSubmoduleTopRep_discrete ℤ Γabs X W hW
  let : Finite C := Finite.of_surjective (invariantCoefficientQuotientProjection ℤ Γabs X I hI)
    (invariantCoefficientQuotientProjection_surjective ℤ Γabs X I hI)
  let : DiscreteTopology C := invariantCoefficientQuotient_discrete ℤ Γabs X I hI
  let : Module ℤ C := C.hV2
  have hA := invariantSubmoduleTopRep_action_continuous ℤ Γabs X W hW hX
  have hC := invariantCoefficientQuotient_action_continuous ℤ Γabs X I hI hX
  have hpA (a : A) : p • a = 0 := Subtype.ext a.property
  have hpC (c : C) : p • c = 0 := by
    obtain ⟨x, rfl⟩ := invariantCoefficientQuotientProjection_surjective ℤ Γabs X I hI c
    rw [← map_nsmul]
    apply (invariantCoefficientQuotientProjection_eq_zero_iff ℤ Γabs X I hI _).mpr
    have hx : p • x ∈ W := by
      change p • (p • x) = 0
      rw [← mul_nsmul, ← pow_two, ← hnp]
      exact hXn x
    exact ⟨⟨p • x, hx⟩, rfl⟩
  have hf : Function.Injective f := invariantSubmoduleInclusion_injective ℤ Γabs X W hW
  have hρA := isPGroup_actionImage_of_injective f hf hρ
  have hρC : IsPGroup p C.ρ.toRepresentation.asGroupHom.range :=
    Representation.isPGroup_quotient_image X.ρ.toRepresentation I hI hρ
  have hg : Function.Surjective S.g :=
    invariantCoefficientQuotientProjection_surjective ℤ Γabs X I hI
  have hexact (x : X) (hx : S.g x = 0) : ∃ a : A, S.f a = x :=
    (invariantCoefficientQuotientProjection_eq_zero_iff ℤ Γabs X I hI x).mp hx
  let : Finite S.X₂ := (inferInstance : Finite X)
  let : Finite S.X₃ := (inferInstance : Finite C)
  let : DiscreteTopology S.X₁ := (inferInstance : DiscreteTopology A)
  let : DiscreteTopology S.X₂ := (inferInstance : DiscreteTopology X)
  let : DiscreteTopology S.X₃ := (inferInstance : DiscreteTopology C)
  have hS := coefficientRangeContinuousModule_shortExact Γabs A X f hf hA hX
  have hD := separableMu_dualContinuousModuleComplex_shortExact K n hn S hf hg hexact hXn hX hC
  let Mu := separableMuTopRep K n
  let D := discreteLinearDual (R := ℤ) (G := Γabs) C Mu
  let : Finite Mu := separableMuTopRep_finite K n hn
  let : Finite D := discreteLinearDual_finite C Mu
  have hDC := discreteLinearDual_action_continuous C Mu hC
    (separableMuTopRep_action_continuous K n)
  exact localTatePairingAdjoints_bijective_of_shortExact K n hn S hS hD
    (hprime A hA hpA hρA) (hprime C hC hpC hρC) (h₃ A hA) (h₃ D hDC)

end JannsenWingberg.Arithmetic
