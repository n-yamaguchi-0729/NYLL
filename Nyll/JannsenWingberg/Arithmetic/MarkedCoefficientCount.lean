/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.FiniteCoefficientCount
public import Nyll.JannsenWingberg.Arithmetic.InitialQuotients
import Nyll.JannsenWingberg.Lifting.FirstWildHom
import Nyll.JannsenWingberg.Tame.TameCrossedHom

/-! # Finite coefficient counts for the marked arithmetic wild group -/

public section

noncomputable section

open CategoryTheory ClassFieldTower.ProP SchemeTheory TopRep
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p

/-- The exact arithmetic wild count for the marked split tame quotient. The second
factor comprises additive maps to the cyclotomic line with its original tame action. -/
theorem card_padicMarkedWildHom
    (Q : Ideal N) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p)
    (A : TopRep.{0} ℤ T) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2)) (hpA : ∀ a : A, p • a = 0) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    Nat.card {f : π.toMonoidHom.ker →ₜ* Multiplicative A //
      ∀ t : T, ∀ x : π.toMonoidHom.ker,
        (f (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (f x).toAdd} =
      Nat.card A *
        Nat.card {f : A →+ ZMod p // ∀ t : T, ∀ a : A, f (A.ρ t a) = (χ t : ZMod p) * f a} := by
  intro π χ
  have hπ : Function.Surjective π :=
    e.symm.surjective.comp (padicTameProjection_surjective p Q)
  have hχ (g : Gp) : χ (π g) = padicModCyclotomicCharacter hζ g := by
    change padicTameModCyclotomicCharacter Q hζ (e (e.symm (padicTameProjection p Q g))) = _
    rw [e.apply_symm_apply, padicTameModCyclotomicCharacter_projection]
  have htame := TamePresentation.card_tameCrossedHom p p dvd_rfl A hA hpA
  rw [card_padicSplitWildHom_prime p π s hs A hA hpA htame,
    card_padicKummerHom_eq_cyclotomic p π hπ A hζ χ hχ]

/-- Above a marked tame level, the exact arithmetic Hom count holds on the
wild image in the actual finite first quotient of the original absolute group. -/
theorem exists_padicInitialWildHom_count
    (Q : Ideal N) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker)
    (A : TopRep.{0} ℤ T) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2)) (hpA : ∀ a : A, p • a = 0)
    (hJA : ∀ t : J.toSubgroup, ∀ a : A, A.ρ t.1 a = a) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let Γ := (markedPreimage π J : Subgroup Gp)
    ∃ F : OpenNormalSubgroup Gp,
      (F : Subgroup Gp) = (closedPowerCommutator p Γ).map Γ.subtype ∧
      let q := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
      let r := q.rangeRestrict
      Nat.card {f : q.range →* Multiplicative A //
        ∀ t : T, ∀ x : π.toMonoidHom.ker,
          (f (r (MulAut.conjNormal (s t) x))).toAdd = A.ρ t (f (r x)).toAdd} =
        Nat.card A *
          Nat.card {f : A →+ ZMod p // ∀ t : T, ∀ a : A, f (A.ρ t a) = (χ t : ZMod p) * f a} := by
  intro π χ Γ
  obtain ⟨F, hF⟩ := exists_openNormal_firstArithmeticLayer p Q e hζ J hJ
  let a (t : T) (x : Multiplicative A) := Multiplicative.ofAdd (A.ρ t x.toAdd)
  have ha (t : J.toSubgroup) (x : Multiplicative A) : a t.1 x = x :=
    congrArg Multiplicative.ofAdd (hJA t x.toAdd)
  let : Finite (Multiplicative A) := inferInstanceAs (Finite A)
  let : DiscreteTopology (Multiplicative A) := inferInstanceAs (DiscreteTopology A)
  let h := firstWildHomEquiv p π s hs J.toSubgroup F hF a ha (fun x => hpA x.toAdd)
  have hCount := card_padicMarkedWildHom p Q e s hs hζ A hA hpA
  exact ⟨F, hF, (Nat.card_congr h).symm.trans hCount⟩

end JannsenWingberg.Arithmetic
end
