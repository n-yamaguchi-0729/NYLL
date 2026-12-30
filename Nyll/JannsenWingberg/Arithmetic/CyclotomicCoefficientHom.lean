/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.Group.Units

/-! # Coordinates on the original cyclotomic coefficient Hom space -/

public section

open CategoryTheory ClassFieldTheory.Brauer TopRep

namespace JannsenWingberg.Arithmetic

universe u v

/-- For the supplied root and the original quotient action, equivariant maps
into the actual Kummer coefficient are exactly the cyclotomic additive forms.
The field, coefficient action and quotient character are unchanged. -/
theorem card_separableKummerHom_eq_cyclotomic
    (K : Type u) [Field K] (n : ℕ) [NeZero n]
    {T : Type v} [Group T] [TopologicalSpace T]
    (π : Gal(SeparableClosure K/K) →ₜ* T) (hπ : Function.Surjective π)
    (A : TopRep.{u} ℤ T) [DiscreteTopology A]
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ n) (χ : T →ₜ* (ZMod n)ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g) :
    let B := TopRep.res π.toMonoidHom A
    Nat.card (B ⟶ separableMuTopRep K n) =
      Nat.card {f : A →+ ZMod n // ∀ t : T, ∀ x : A, f (A.ρ t x) = (χ t : ZMod n) * f x} := by
  intro B
  let M := separableMuTopRep K n
  let : Module ℤ A := A.hV2
  let : Module ℤ B := B.hV2
  let : Module ℤ M := M.hV2
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology A)
  let e := separableMuCoordinates K n hζ
  have he (g : Gal(SeparableClosure K/K)) (x : ZMod n) :
      M.ρ g (e x) = e ((χ (π g) : ZMod n) * x) := by
    have hf := (hζ.autToPow_spec K g).symm
    rw [← hχ g] at hf
    exact (separableMuCoordinates_equivariant K n hζ g (χ (π g) : ZMod n) hf x).symm
  let X := {f : A →+ ZMod n // ∀ t : T, ∀ x : A, f (A.ρ t x) = (χ t : ZMod n) * f x}
  let toCoord (f : B ⟶ M) : X := by
    let f₀ : A →+ M := f.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
    refine ⟨e.symm.toAddMonoidHom.comp f₀, ?_⟩
    intro t x
    obtain ⟨g, rfl⟩ := hπ t
    apply e.injective
    change e (e.symm (f (B.ρ g x))) = e ((χ (π g) : ZMod n) * e.symm (f x))
    rw [e.apply_symm_apply, ← he, e.apply_symm_apply]
    exact f.hom.isIntertwining g x
  let fromCoord (f : X) : B ⟶ M := by
    let f₀ : B →+ M := e.toAddMonoidHom.comp f.val
    let l : B →ₗ[ℤ] M :=
      { toFun := f₀
        map_add' := f₀.map_add
        map_smul' := fun m x =>
          (congrArg f₀ (int_smul_eq_zsmul B.hV2 m x)).trans
            ((map_zsmul f₀ m x).trans (int_smul_eq_zsmul M.hV2 m (f₀ x)).symm) }
    exact ConcreteCategory.ofHom (C := TopRep ℤ Gal(SeparableClosure K/K))
      { toLinearMap := l
        cont := continuous_of_discreteTopology
        isIntertwining' := fun g => by
          apply ContinuousLinearMap.ext
          intro x
          change e (f.val (A.ρ (π g) x)) = M.ρ g (e (f.val x))
          rw [f.property, he] }
  refine Nat.card_congr ⟨toCoord, fromCoord, ?_, ?_⟩
  · intro f
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext (π₁ := B.ρ) (π₂ := M.ρ)
    apply ContinuousLinearMap.ext
    intro x
    exact e.apply_symm_apply (f x)
  · intro f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact e.symm_apply_apply (f.val x)

end JannsenWingberg.Arithmetic
