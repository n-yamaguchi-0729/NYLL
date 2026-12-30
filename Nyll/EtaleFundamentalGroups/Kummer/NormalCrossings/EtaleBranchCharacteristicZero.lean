/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ArithmeticAllBranchCharacteristicZero
public import Nyll.SchemeTheory.FunctionFields.IntegerBase
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.SchemeTheory.Divisors.SurjectiveArithmeticBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import StacksFrontier.RingTheory.Etale.Height
import StacksFrontier.RingTheory.QuasiFinite.Dimension

/-!
# Characteristic-zero branches on etale normal-crossings charts

Height-one primes contract to height-one primes along an etale stalk map.
Consequently, characteristic zero along every branch of a horizontal
boundary passes to the strict chart witnessing normal crossings.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- An étale stalk map preserves heights. Flatness gives going down,
and quasi-finiteness at the selected prime gives the reverse bound by Stacks 00QF. -/
theorem Ideal.height_comap_stalkMap_of_etale
    {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] (y : Y)
    (q : Ideal (Y.presheaf.stalk y)) [q.IsPrime] :
    (q.comap (f.stalkMap y).hom).height = q.height := by
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let φ : R →+* S := (f.stalkMap y).hom
  let : Algebra R S := φ.toAlgebra
  let : Module.Flat R S := Flat.stalkMap f y
  let : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f y
  let : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f y
  let : Algebra.QuasiFinite R S := inferInstance
  let p : Ideal R := q.comap φ
  let : p.IsPrime := Ideal.IsPrime.comap φ
  let : q.LiesOver p := ⟨rfl⟩
  exact le_antisymm (Ideal.height_le_height_of_liesOver_of_hasGoingDown p q)
    (Ideal.height_le_height_of_liesOver_of_quasiFiniteAt p q)

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- Characteristic zero along every height-one boundary branch passes through
an etale chart.  The proof contracts a chart prime through the stalk map;
support functoriality supplies containment of the original stalk ideal, so no
affineness hypothesis or global stalk-ideal comparison is required. -/
theorem HasCharacteristicZeroBranchesAt.comap_of_etale
    [IsLocallyNoetherian X]
    {I : X.IdealSheafData} (f : Y ⟶ X) [Etale f] (y : Y)
    (hI : I.HasCharacteristicZeroBranchesAt (f y)) :
    (I.comap f).HasCharacteristicZeroBranchesAt y := by
  let : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian f
  intro q hqPrime hqheight hIq
  let : q.IsPrime := hqPrime
  let φ : X.presheaf.stalk (f y) →+* Y.presheaf.stalk y :=
    (f.stalkMap y).hom
  let p : Ideal (X.presheaf.stalk (f y)) := q.comap φ
  let : p.IsPrime := Ideal.IsPrime.comap φ
  have hpheight : p.height = 1 :=
    (Ideal.height_comap_stalkMap_of_etale f y q).trans hqheight
  let qSpec : Spec (Y.presheaf.stalk y) := ⟨q, hqPrime⟩
  let pSpec : Spec (X.presheaf.stalk (f y)) := ⟨p, inferInstance⟩
  have hpoint :
      X.fromSpecStalk (f y) pSpec = f (Y.fromSpecStalk y qSpec) := by
    change
      (Spec.map (f.stalkMap y) ≫ X.fromSpecStalk (f y)) qSpec =
        (Y.fromSpecStalk y ≫ f) qSpec
    exact congrArg (fun g ↦ g qSpec)
      (Scheme.SpecMap_stalkMap_fromSpecStalk f)
  have hySupport :
      Y.fromSpecStalk y qSpec ∈ (I.comap f).support :=
    ((I.comap f).mem_support_fromSpecStalk_iff_stalkIdeal_le y qSpec).2 hIq
  have hpSupport : X.fromSpecStalk (f y) pSpec ∈ I.support := by
    rw [hpoint]
    rw [support_comap] at hySupport
    exact hySupport
  have hIp : I.stalkIdeal (f y) ≤ p :=
    (I.mem_support_fromSpecStalk_iff_stalkIdeal_le (f y) pSpec).1 hpSupport
  let : CharZero (X.presheaf.stalk (f y) ⧸ p) :=
    hI p inferInstance hpheight hIp
  exact charZero_of_injective_ringHom
    (Ideal.quotientMap_injective (I := q) (f := φ))

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.EffectiveCartierDivisor

variable {X S : Scheme.{u}}

/-- A horizontal normal-crossings boundary has an etale strict chart whose
height-one boundary branches all have characteristic zero. -/
theorem IsHorizontalOver.exists_etaleStrictChart_hasCharacteristicZeroBranchesAt
    [IsLocallyNoetherian X] [IsIntegral S]
    (D : EffectiveCartierDivisor X) (structural : X ⟶ S)
    (hHorizontal : D.IsHorizontalOver structural)
    [CharZero (S.residueField (genericPoint S))]
    {x : X} (hNC : D.val.IsNormalCrossingsAt x) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (u : U),
      Etale f ∧ f u = x ∧ (D.val.comap f).IsStrictNormalCrossings ∧
        (D.val.comap f).HasCharacteristicZeroBranchesAt u := by
  obtain ⟨U, f, u, hf, hfu, hstrict⟩ := hNC
  let : Etale f := hf
  refine ⟨U, f, u, hf, hfu, hstrict, ?_⟩
  apply IdealSheafData.HasCharacteristicZeroBranchesAt.comap_of_etale f u
  simpa only [hfu] using
    hHorizontal.hasCharacteristicZeroBranchesAt D structural (f u)

section IntegerBase

attribute [local instance] AlgebraicGeometry.uliftIntegerBaseIsDomain

/-- Integer-base specialization of the horizontal etale-chart theorem. -/
theorem IsHorizontalOver.exists_etaleStrictChart_hasCharacteristicZeroBranchesAt_overIntegers
    [IsLocallyNoetherian X]
    (D : EffectiveCartierDivisor X)
    (hHorizontal : D.IsHorizontalOver (specULiftZIsTerminal.from X))
    {x : X} (hNC : D.val.IsNormalCrossingsAt x) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (u : U),
      Etale f ∧ f u = x ∧ (D.val.comap f).IsStrictNormalCrossings ∧
        (D.val.comap f).HasCharacteristicZeroBranchesAt u := by
  let B := Spec (CommRingCat.of (ULift.{u} ℤ))
  let e : B.residueField (genericPoint B) ≃+* ℚ :=
    specULiftZGenericResidueFieldEquivQ
  let : CharZero (B.residueField (genericPoint B)) :=
    e.toRingHom.charZero
  exact hHorizontal.exists_etaleStrictChart_hasCharacteristicZeroBranchesAt
    D (specULiftZIsTerminal.from X) hNC

/-- Componentwise surjectivity over the integer base supplies the same
characteristic-zero etale strict chart. -/
theorem HasSurjectiveComponentsOverIntegers.exists_etaleStrictChart_hasCharacteristicZeroBranchesAt
    [IsLocallyNoetherian X]
    (D : EffectiveCartierDivisor X)
    (hD : D.HasSurjectiveComponentsOverIntegers)
    {x : X} (hNC : D.val.IsNormalCrossingsAt x) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (u : U),
      Etale f ∧ f u = x ∧ (D.val.comap f).IsStrictNormalCrossings ∧
        (D.val.comap f).HasCharacteristicZeroBranchesAt u :=
  IsHorizontalOver.exists_etaleStrictChart_hasCharacteristicZeroBranchesAt_overIntegers
    D hD.isHorizontalOverIntegers hNC

end IntegerBase

end AlgebraicGeometry.Scheme.EffectiveCartierDivisor

end
