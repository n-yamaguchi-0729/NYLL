/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
import Nyll.GaloisCohomology.Topology.ContinuousCharacterDuality
import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv

/-! # Power classes in the fixed primitive-root cohomology coordinate -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ClassFieldTower.Cohomology ContinuousCohomology KummerTheory
open scoped ContRepresentation

universe u

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

private theorem exists_integralCharacterClassAddEquiv
    (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    ∃ e : ContinuousH1ZMod (p := p) (G := G) ≃+
      continuousCohomology 1 (trivialIntegralZModPLifted p G),
      ∀ c, e c = integralCharacterClass c := by
  let A := trivialIntegralZModPLifted p G
  let H := ContinuousH1ZMod (p := p) (G := G)
  let : Finite A := inferInstanceAs (Finite (ULift.{u} (ZMod p)))
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
  have hpA (a : A) : p • a = 0 := by
    apply ULift.ext
    change p • a.down = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let cE := trivialH1ContinuousCharacterEquiv A (fun _ _ => rfl) p hpA
  let f : Additive (G →ₜ* Multiplicative A) ≃+ H :=
    { toFun c :=
        { toFun x := (c.toMul x.toMul).toAdd.down
          map_zero' := congrArg (fun y : Multiplicative A => y.toAdd.down) (map_one c.toMul)
          map_add' x y := congrArg (fun z : Multiplicative A => z.toAdd.down)
            (map_mul c.toMul x.toMul y.toMul)
          continuous_toFun := (continuous_of_discreteTopology :
            Continuous (fun z : Multiplicative A => z.toAdd.down)).comp c.toMul.continuous }
      invFun c := Additive.ofMul
        { toFun g := Multiplicative.ofAdd (ULift.up (c (Additive.ofMul g)))
          map_one' := congrArg (fun z : ZMod p => Multiplicative.ofAdd (ULift.up z : A))
            c.map_zero
          map_mul' x y := congrArg (fun z : ZMod p => Multiplicative.ofAdd (ULift.up z : A))
            (c.map_add (Additive.ofMul x) (Additive.ofMul y))
          continuous_toFun := (continuous_of_discreteTopology :
            Continuous (fun z : ZMod p => Multiplicative.ofAdd (ULift.up z : A))).comp
            c.continuous_toFun }
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := ContinuousAddMonoidHom.ext fun _ => rfl }
  let e := cE.trans f
  refine ⟨e.symm, fun c => e.injective ?_⟩
  rw [e.apply_symm_apply]
  apply ContinuousAddMonoidHom.ext
  intro x
  have h := trivialH1ContinuousCharacterEquiv_π_apply A (fun _ _ => rfl) p hpA
    (characterCrossedHom c).toCocycle x.toMul
  change c x = ((cE (π A 1 (characterCrossedHom c).toCocycle)).toMul x.toMul).toAdd.down
  rw [h, crossedHomOfCocycle_toCocycle]
  rfl

/-- The original local Kummer correspondence in a specified primitive-root
coordinate is a linear equivalence, with the given degree-one cohomology class
on every power class. -/
theorem exists_primitiveKummerPowerClassCharacterEquiv
    (L : Type u) [Field L] (p : ℕ) [Fact p.Prime] (hpL : (p : L) ≠ 0)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    letI : Module (ZMod p) (Additive (PowerClassGroup L n)) := powerClassZModModule L n
    ∃ e : Additive (PowerClassGroup L n) ≃ₗ[ZMod p]
        ContinuousH1ZMod (p := p) (G := Gal(SeparableClosure L/L)),
      ∀ (a : Lˣ), primitiveKummerClassOfCharacter L p hζ
        (e (Additive.ofMul (powerClass L n a))) =
        separableKummerH1Class L n hpL a := by
  intro n
  let : Module (ZMod p) (Additive (PowerClassGroup L n)) := powerClassZModModule L n
  let G := Gal(SeparableClosure L/L)
  obtain ⟨c, hc⟩ := exists_integralCharacterClassAddEquiv p G
  let i : trivialIntegralZModPLifted p G ≅ separableMuTopRep L p :=
    primitiveKummerTrivialIso L p hζ
  let idG := ContinuousMonoidHom.id G
  let φ : TopRep.res idG (trivialIntegralZModPLifted p G) ⟶ separableMuTopRep L p := i.hom
  let m := ContinuousCohomology.map idG φ 1
  let d := c.trans (AddEquiv.ofBijective m.hom.toLinearMap.toAddMonoidHom
    (map_bijective_of_coeffIso i 1))
  let k := (separableMuH1EquivPowerClasses L n hpL).toAdditive
  let e : Additive (PowerClassGroup L n) ≃+
      ContinuousH1ZMod (p := p) (G := G) := k.trans d.symm
  let eL := e.toAddMonoidHom.toZModLinearMap p
  refine ⟨LinearEquiv.ofBijective eL e.bijective, fun a => ?_⟩
  change m (integralCharacterClass (d.symm (k (Additive.ofMul (powerClass L n a))))) = _
  rw [← hc]
  exact d.apply_symm_apply _

end JannsenWingberg.Arithmetic
