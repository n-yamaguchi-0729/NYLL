/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.DegZeroUniqueConormConstantExtension
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.TorsionDescentConstantExtension
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.MkEqDvdOrdMemTorsion

/-! # Torsion and injective change of constants -/

@[expose] public section

namespace AlgebraicCurve.Pic0

private theorem count_torsion {k L E M : Type*} [Field k] [Field L] [Field E] [Field M]
    [Algebra k L] [Algebra E M] (f : Pic0 k L →+ Pic0 E M) (inj : Function.Injective f)
    (n : ℕ) (lift : ∀ y ∈ torsion E M n, ∃ x, f x = y) :
    Nat.card (torsion E M n) = Nat.card (torsion k L n) := by
  let r : torsion k L n → torsion E M n := fun x =>
    ⟨f x.val, mem_torsion.mpr (by rw [← map_zsmul, mem_torsion.mp x.property, map_zero])⟩
  symm
  apply Nat.card_eq_of_bijective r
  refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)), ?_⟩
  intro y
  obtain ⟨x, eq⟩ := lift y.val y.property
  have killed : x ∈ torsion k L n := by
    apply mem_torsion.mpr
    apply inj
    rw [map_zsmul, eq, mem_torsion.mp y.property, map_zero]
  exact ⟨⟨x, killed⟩, Subtype.ext eq⟩

theorem natCard_torsion_eq_of_constantFieldExtension (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Pic0.torsion K' F' n) = Nat.card (Pic0.torsion K F n) := by
  classical
  choose r liesOver orders unique using
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F K' F' hfg hfg' hgen
  have inj : Function.Injective r := by
    intro p q eq
    exact Place.ext ((liesOver p).symm.trans (by rw [eq, liesOver]))
  let push := Divisor.degZero.mapPoints IsCurveOver.deg_eq_one_of_isAlgClosed
    IsCurveOver.deg_eq_one_of_isAlgClosed r
  have above (D : Divisor.degZero (K := K) (F := F)) (w : Place K' F') (p : Place K F)
      (hw : w.toValuationSubring.comap (algebraMap F F') = p.toValuationSubring) :
      (push D).val w = D.val p := by
    rw [unique p w hw]
    exact Finsupp.mapDomain_apply_of_injective inj D.val p
  have away (D : Divisor.degZero (K := K) (F := F)) (w : Place K' F')
      (hw : ∀ p : Place K F, w.toValuationSubring.comap (algebraMap F F') ≠ p.toValuationSubring) :
      (push D).val w = 0 := by
    change Finsupp.mapDomain r D.val w = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨p, rfl⟩
    exact hw p (liesOver p)
  have principal (D : Divisor.degZero (K := K) (F := F)) :
      (push D).val.IsPrincipal ↔ D.val.IsPrincipal := by
    refine ⟨Divisor.isPrincipal_of_constantFieldExtension K F K' F' hfg hfg' hgen
      D.val (push D).val (above D) (away D), ?_⟩
    rintro ⟨x, nx, ord⟩
    refine ⟨algebraMap F F' x, (map_ne_zero _).mpr nx, fun w => ?_⟩
    by_cases lies : ∃ p : Place K F, w.toValuationSubring.comap (algebraMap F F') =
        p.toValuationSubring
    · obtain ⟨p, hw⟩ := lies
      rw [above D w p hw, unique p w hw, orders, ord]
    · have generic : ConstantDescent.IsGeneric K F w := not_exists.mp lies
      obtain ⟨z, -, finite⟩ := hfg
      exact (away D w generic).trans (generic.ord_algebraMap z x).symm
  let transfer : Pic0 K F →+ Pic0 K' F' :=
    QuotientAddGroup.map _ _ push (fun D h => (principal D).mpr h)
  have faithful : Function.Injective transfer := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨D, rfl⟩ := mk_surjective c
    exact (mk_eq_zero_iff D).mpr ((principal D).mp ((mk_eq_zero_iff (push D)).mp hc))
  apply count_torsion transfer faithful n
  intro y hy
  obtain ⟨B, z, rfl, nz, -, val⟩ := exists_mk_eq_and_dvd_ord_of_mem_torsion hy
  obtain ⟨D, a, na, tors, same, off⟩ :=
    Divisor.exists_torsion_descent_of_constantFieldExtension K F K' F' hfg hfg' hgen n hn B.val
      ⟨z, nz, fun w => (val w).symm⟩
  have deg : D.degree = 0 := by
    obtain ⟨b, nb, ord⟩ := tors
    have rel : Divisor.IsPrincipal ((n : ℤ) • D) := by
      refine ⟨b, nb, fun p => ?_⟩
      rw [smul_apply, smul_eq_mul, ord]
    have zero := Divisor.degree_eq_zero_of_isPrincipal rel
    rw [map_zsmul, smul_eq_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (Int.natCast_ne_zero.mpr hn)
  let A : Divisor.degZero (K := K) (F := F) := ⟨D, Divisor.mem_degZero.mpr deg⟩
  refine ⟨mk A, ?_⟩
  have diff : mk (B - push A) = 0 := by
    apply (mk_eq_zero_iff _).mpr
    refine ⟨a, na, fun w => ?_⟩
    change (B.val - (push A).val) w = w.ord a
    rw [sub_apply]
    by_cases lies : ∃ p : Place K F, w.toValuationSubring.comap (algebraMap F F') =
        p.toValuationSubring
    · obtain ⟨p, hp⟩ := lies
      rw [same p w hp, above A w p hp]
      exact add_sub_cancel_left _ _
    · rw [off w (not_exists.mp lies), away A w (not_exists.mp lies), sub_zero]
  change (QuotientAddGroup.mk' (degreeRelations K' F')) (B - push A) = 0 at diff
  rw [map_sub] at diff
  exact (sub_eq_zero.mp diff).symm

end AlgebraicCurve.Pic0
