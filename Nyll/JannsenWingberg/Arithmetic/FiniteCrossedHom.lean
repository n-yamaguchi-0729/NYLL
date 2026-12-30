/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Nyll.GaloisCohomology.Topology.ContinuousH1CoprimeNormalImage
public import Nyll.JannsenWingberg.Arithmetic.CofinalCharacterDimension

/-! # Finiteness of arithmetic crossed homomorphisms -/

@[expose] public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ContinuousCohomology TopRep CyclotomicMarking
open scoped ContRepresentation

section OpenSubgroup

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem crossedHom_ext {A : TopRep.{u} ℤ G} {c d : CrossedHom A}
    (h : ∀ g, c.toFun g = d.toFun g) : c = d := by
  cases c
  cases d
  congr 1
  exact funext h

private theorem finite_crossedHom_of_openSubgroup (p : ℕ) [Fact p.Prime]
    (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A] (hA : ∀ a : A, p • a = 0)
    (U : OpenSubgroup G) (hTriv : ∀ (u : U) (a : A), A.ρ u.val a = a)
    [Finite (G ⧸ U.toSubgroup)] [Finite (U →ₜ* Multiplicative (ZMod p))] :
    Finite (CrossedHom A) := by
  let : Module (ZMod p) A := AddCommGroup.zmodModule hA
  let I := Module.Basis.ofVectorSpaceIndex (ZMod p) A
  let basis : Module.Basis I (ZMod p) A := Module.Basis.ofVectorSpace (ZMod p) A
  let coord : A ≃+ (I →₀ ZMod p) := basis.repr.toAddEquiv
  let character (c : CrossedHom A) (i : I) : U →ₜ* Multiplicative (ZMod p) :=
    { toFun := fun u => Multiplicative.ofAdd (coord (c.toFun u.val) i)
      map_one' := by
        apply Multiplicative.toAdd.injective
        change coord (c.toFun 1) i = 0
        rw [c.map_one, map_zero, zero_apply]
      map_mul' := fun u v => by
        apply Multiplicative.toAdd.injective
        change coord (c.toFun (u.val * v.val)) i =
          coord (c.toFun u.val) i + coord (c.toFun v.val) i
        rw [c.map_mul, hTriv u, map_add, add_apply]
      continuous_toFun :=
        (continuous_of_discreteTopology :
          Continuous fun a : A => Multiplicative.ofAdd (coord a i)).comp
          (c.continuous_toFun.comp continuous_subtypeVal) }
  let code (c : CrossedHom A) :
      (I → U →ₜ* Multiplicative (ZMod p)) × ((G ⧸ U.toSubgroup) → A) :=
    (character c, fun q => c.toFun q.out)
  apply Finite.of_injective code
  intro c d h
  have hSubgroup (u : U) : c.toFun u.val = d.toFun u.val := by
    apply coord.injective
    apply Finsupp.ext
    intro i
    have hCoordinate := congrFun (congrArg Prod.fst h) i
    have hValue := congrArg Multiplicative.toAdd (DFunLike.congr_fun hCoordinate u)
    change coord (c.toFun u.val) i = coord (d.toFun u.val) i at hValue
    exact hValue
  apply crossedHom_ext
  intro g
  let q : G ⧸ U.toSubgroup := QuotientGroup.mk g
  have hRep : c.toFun q.out = d.toFun q.out := congrFun (congrArg Prod.snd h) q
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  change q.out = g * u.val at hu
  rw [hu, c.map_mul, d.map_mul, hSubgroup ⟨u.val, u.property⟩] at hRep
  exact add_right_cancel hRep

end OpenSubgroup

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)

local instance crossedHomGaloisIsTopologicalGroup : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp Kp Ωp))

local instance crossedHomGaloisCompactSpace : CompactSpace Gp :=
  inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp Kp Ωp))

/-- Continuous crossed homomorphisms from the actual p-adic absolute Galois group
to a finite elementary abelian coefficient with continuous action form a finite set. -/
theorem finite_padicCrossedHom (A : TopRep ℤ Gp) [Finite A] [DiscreteTopology A]
    (hContinuous : Continuous (fun ga : Gp × A => A.ρ ga.1 ga.2))
    (hExponent : ∀ a : A, p • a = 0) : Finite (CrossedHom A) := by
  obtain ⟨ζ, hζ⟩ := exists_padic_primitiveRoot (p := p)
  let χ := padicModCyclotomicCharacter hζ
  let c₀ : CrossedHom A :=
    { toFun := fun _ => 0
      continuous_toFun := continuous_const
      map_mul := fun g _ => by rw [map_zero, add_zero] }
  let ρ := crossedAffinePerm A c₀
  have hρ : IsOpen (ρ.ker : Set Gp) :=
    (crossedAffinePerm_locallyConstant A hContinuous c₀).isOpen_fiber 1
  have hχ : IsOpen (χ.toMonoidHom.ker : Set Gp) :=
    (isOpen_discrete ({1} : Set (ZMod p)ˣ)).preimage χ.continuous_toFun
  let U : OpenSubgroup Gp := ⟨ρ.ker ⊓ χ.toMonoidHom.ker, hρ.inter hχ⟩
  have hFixed (g : U) : (g : Gp) ζ = ζ := by
    have hg : padicModCyclotomicCharacter hζ g.val = 1 := MonoidHom.mem_ker.mp g.property.2
    rw [padicModCyclotomicCharacter_spec hζ, hg, Units.val_one,
      ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]
  have hCard := card_openCharacters_of_fixed_primitiveRoot p U hζ hFixed
  let : Finite (U →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hCard ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  apply finite_crossedHom_of_openSubgroup p A hExponent U
  intro g a
  have hg := MonoidHom.mem_ker.mp g.property.1
  have hValue := congrArg (fun s : Equiv.Perm A => s a) hg
  change 0 + A.ρ g.val a = a at hValue
  simpa only [zero_add] using hValue

end JannsenWingberg.Arithmetic
