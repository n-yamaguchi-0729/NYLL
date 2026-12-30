/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed

/-! # Transport of degree-zero divisors through a relation -/

@[expose] public section

namespace AlgebraicCurve.Divisor.degZero

open AlgebraicCurves.Divisors.Proofs
open Divisor_degree_mapDomain_filter_add_degree_mapDomain_filter_eq_degree_of_deg_eq_one.FibreDegree

section

variable {k L E M : Type*} [Field k] [Field L] [Field E] [Field M]
    [Algebra k L] [Algebra E M]

/-- Total mass agrees with degree when all places are rational. -/
noncomputable def mapPoints (source : ∀ p : Place k L, p.deg = 1)
    (target : ∀ q : Place E M, q.deg = 1) (r : Place k L → Place E M) :
    degZero (K := k) (F := L) →+ degZero (K := E) (F := M) where
  toFun D := ⟨Finsupp.mapDomain r D.val, mem_degZero.mpr (by
    rw [degree_eq_tmass target, tmass_mapDomain, ← degree_eq_tmass source]
    exact mem_degZero.mp D.property)⟩
  map_zero' := Subtype.ext (map_zero (Finsupp.mapDomain.addMonoidHom r : Divisor k L →+
    Divisor E M))
  map_add' D B := Subtype.ext (map_add (Finsupp.mapDomain.addMonoidHom r) D.val B.val)

theorem unique_extension (source : ∀ p : Place k L, p.deg = 1)
    (target : ∀ q : Place E M, q.deg = 1) (R : Place E M → Place k L → Prop)
    (lift : ∀ p, ∃! q, R q p)
    (separate : ∀ q p s, R q p → R q s → p = s)
    (D : degZero (K := k) (F := L)) :
    ∃! B : degZero (K := E) (F := M),
      (∀ q p, R q p → B.val q = D.val p) ∧
      (∀ q, (∀ p, ¬R q p) → B.val q = 0) := by
  classical
  choose r hr using fun p => (lift p).exists
  have inj : Function.Injective r := fun p s eq =>
    separate (r s) p s (eq ▸ hr p) (hr s)
  let B := mapPoints source target r D
  have over (q p) (h : R q p) : B.val q = D.val p := by
    rw [(lift p).unique h (hr p)]
    exact Finsupp.mapDomain_apply_of_injective inj D.val p
  have away (q) (h : ∀ p, ¬R q p) : B.val q = 0 := by
    change Finsupp.mapDomain r D.val q = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨p, rfl⟩
    exact h p (hr p)
  refine ⟨B, ⟨over, away⟩, ?_⟩
  rintro C ⟨onImage, offImage⟩
  refine Subtype.ext (Finsupp.ext fun q => ?_)
  by_cases existsOver : ∃ p, R q p
  · obtain ⟨p, hp⟩ := existsOver
    exact (onImage q p hp).trans (over q p hp).symm
  · exact (offImage q (not_exists.mp existsOver)).trans (away q (not_exists.mp existsOver)).symm

end

theorem existsUnique_conorm_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (D : Divisor.degZero (K := K) (F := F)) :
    ∃! D' : Divisor.degZero (K := K') (F := F'),
      (∀ (v' : Place K' F') (v : Place K F),
        v'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring →
          (D' : Divisor K' F') v' = (D : Divisor K F) v) ∧
      (∀ v' : Place K' F',
        (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
          (D' : Divisor K' F') v' = 0) := by
  refine unique_extension IsCurveOver.deg_eq_one_of_isAlgClosed
    IsCurveOver.deg_eq_one_of_isAlgClosed
    (fun (q : Place K' F') (p : Place K F) => q.toValuationSubring.comap (algebraMap F F') =
      p.toValuationSubring) ?_ ?_ D
  · intro p
    obtain ⟨q, restrict, -, unique⟩ :=
      Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F K' F' hfg hfg' hgen p
    exact ⟨q, restrict, unique⟩
  · exact fun _ _ _ hp hs => Place.ext (hp.symm.trans hs)

end AlgebraicCurve.Divisor.degZero
