/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking
public import Nyll.JannsenWingberg.Arithmetic.OpenGaloisCharacter
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition

/-! # Transport of nonzero character cups to actual marked arithmetic preimages -/

@[expose] public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open SchemeTheory EtaleFundamentalGroups.Inertia ArithmeticTame CyclotomicMarking

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

section Equivalence

universe u

variable {p : ℕ} {G H : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Pullback along a continuous group isomorphism preserves existence of a nonzero
cup of two mod-`p` characters. -/
theorem exists_nonzero_characterCup_of_equiv (e : H ≃ₜ* G)
    (h : ∃ a b : ContinuousH1ZMod (p := p) (G := G),
      continuousH1CupProductLifted (p := p) (G := G) a b ≠ 0) :
    ∃ a b : ContinuousH1ZMod (p := p) (G := H),
      continuousH1CupProductLifted (p := p) (G := H) a b ≠ 0 := by
  let f := ContinuousMonoidHom.ofClass e
  let g := ContinuousMonoidHom.ofClass e.symm
  let r := continuousH1ZModRestriction (p := p) f
  obtain ⟨a, b, hab⟩ := h
  have hRoundTrip (c : ContinuousH1ZMod (p := p) (G := G)) :
      continuousH1ZModRestriction (p := p) g (r c) = c := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change c (Additive.ofMul (e (e.symm x.toMul))) = c x
    exact congrArg (fun z : G => c (Additive.ofMul z)) (e.apply_symm_apply x.toMul)
  refine ⟨r a, r b, fun hz => hab ?_⟩
  have hBack := congrArg (continuousCohomologyZModPMapLifted p g 2).hom hz
  rw [continuousCohomologyZModPMapLifted_continuousH1Cup, map_zero,
    hRoundTrip, hRoundTrip] at hBack
  exact hBack

/-- In characteristic zero, the separable-closure presentation supplies the
same nonzero cup on the algebraic-closure absolute Galois group. -/
theorem exists_nonzero_absoluteCup_of_separable (L : Type u) [Field L] [CharZero L]
    (h : ∃ a b : ContinuousH1ZMod (p := p) (G := Gal(SeparableClosure L/L)),
      continuousH1CupProductLifted (p := p) (G := Gal(SeparableClosure L/L)) a b ≠ 0) :
    ∃ a b : ContinuousH1ZMod (p := p) (G := Field.absoluteGaloisGroup L),
      continuousH1CupProductLifted (p := p) (G := Field.absoluteGaloisGroup L) a b ≠ 0 :=
  exists_nonzero_characterCup_of_equiv
    (KummerTheory.absoluteGaloisClosureEquiv L (SeparableClosure L)).symm h

end Equivalence

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p

local instance separableGaloisIsTopologicalGroup (K : Type*) [Field K] :
    IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance openSubgroupIsTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup G) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

local instance openNormalSubgroupIsTopologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenNormalSubgroup G) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toOpenSubgroup)

/-- Every finite extension of `ℚ_p` containing a primitive `p`-th root has a nonzero
cup of two continuous mod-`p` characters. -/
abbrev FiniteExtensionHasNonzeroCup : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [Algebra Kp E] [FiniteDimensional Kp E]
    (ζE : E), IsPrimitiveRoot ζE p →
    ∃ a b : ContinuousH1ZMod (p := p) (G := Field.absoluteGaloisGroup E),
      continuousH1CupProductLifted (p := p) (G := Field.absoluteGaloisGroup E) a b ≠ 0

variable (hLocalCup : FiniteExtensionHasNonzeroCup p)

include hLocalCup in
/-- The actual open subgroup of any finite p-adic extension has a nonzero cup
when it fixes a primitive root. The local cup is transported from its same
finite fixed field, whose p-adic degree is supplied by the original tower. -/
theorem exists_padicFiniteExtension_openCup_of_fixed_primitiveRoot
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    (U : OpenSubgroup Gal(SeparableClosure K/K))
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p)
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) ζ = ζ) :
    ∃ a b : ContinuousH1ZMod (p := p) (G := U),
      continuousH1CupProductLifted (p := p) (G := U) a b ≠ 0 := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap Kp K).injective
  have hp : p.Prime := Fact.out
  obtain ⟨E, hFinite, _, _, ⟨ζE, hζE⟩, ⟨e⟩⟩ :=
    exists_open_fixedField_of_fixed_primitiveRoot K U hp.pos hζ hFixed
  let : FiniteDimensional K E := hFinite
  let : FiniteDimensional Kp E := FiniteDimensional.trans Kp K E
  let : IsTopologicalGroup (Field.absoluteGaloisGroup E) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp E (AlgebraicClosure E)))
  exact exists_nonzero_characterCup_of_equiv e
    (hLocalCup E ζE ((mem_primitiveRoots hp.pos).mp hζE))

include hLocalCup in
/-- A nonzero cup on the absolute Galois group of a finite fixed field
gives a nonzero cup on the original open subgroup fixing a primitive root. -/
theorem exists_openCup_of_fixed_primitiveRoot (U : OpenSubgroup Gp)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (hFixed : ∀ g : U, (g : Gp) ζ = ζ) :
    ∃ a b : ContinuousH1ZMod (p := p) (G := U),
      continuousH1CupProductLifted (p := p) (G := U) a b ≠ 0 :=
  exists_padicFiniteExtension_openCup_of_fixed_primitiveRoot p hLocalCup Kp U hζ hFixed

include hLocalCup in
/-- On a marked open preimage in the mod-`p` cyclotomic kernel, nonzero local cups
transport through the original finite fixed field. -/
theorem exists_markedPreimageCup_of_local (Q : Ideal B) [Q.IsMaximal]
    (e : T ≃ₜ* PadicTameQuotient p Q) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p)
    (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.ofClass e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.ofClass e.symm).comp (padicTameProjection p Q)
    ∃ a b : ContinuousH1ZMod (p := p) (G := markedPreimage π J),
      continuousH1CupProductLifted (p := p) (G := markedPreimage π J) a b ≠ 0 := by
  intro π
  let U := (markedPreimage π J).toOpenSubgroup
  change ∃ a b : ContinuousH1ZMod (p := p) (G := U),
    continuousH1CupProductLifted (p := p) (G := U) a b ≠ 0
  apply exists_openCup_of_fixed_primitiveRoot p hLocalCup U hζ
  intro g
  have hg : π (g : Gp) ∈ J.toSubgroup := g.property
  have hχ := MonoidHom.mem_ker.mp (hJ hg)
  change padicTameModCyclotomicCharacter Q hζ (e (e.symm (padicTameProjection p Q g.val))) = 1 at hχ
  rw [e.apply_symm_apply, padicTameModCyclotomicCharacter_projection Q hζ] at hχ
  rw [padicModCyclotomicCharacter_spec hζ, hχ, Units.val_one,
    ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]

end JannsenWingberg.Arithmetic
