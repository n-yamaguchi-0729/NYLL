/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousSectionsH0
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearMapHomogeneousSubmoduleTwistObjTopValEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpacePolynomialNatDegreeLeFinrankH0TwistEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceH0TwistHomogeneousValEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSubsingletonHSuccTwistH0
public import Nyll.SchemeTheory.RingTheory.Polynomial.NatPolynomialEvalEqEqMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccEqMacaulayPow

/-! # Extending generation of twisted sections from the stable range -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO)

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

/-- A family of subspaces with polynomial dimension fills the ambient spaces
as soon as both polynomials apply, provided it does so eventually. -/
private theorem fullFromTail {k : Type} [Field k] {V : ℕ → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (W : ∀ i, Submodule k (V i)) {m : ℕ} {P Q : Polynomial ℚ}
    (sub : ∀ i, m ≤ i → (Module.finrank k (W i) : ℚ) = P.eval (i : ℚ))
    (ambient : ∀ i, m ≤ i → (Module.finrank k (V i) : ℚ) = Q.eval (i : ℚ))
    (eventual : ∃ b, ∀ i, b ≤ i → W i = ⊤) (d : ℕ) (hd : m ≤ d)
    (positive : 0 < Module.finrank k (W d)) : W d = ⊤ := by
  obtain ⟨b, hb⟩ := eventual
  have same : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((m + b + i : ℕ) : ℚ))
      (fun i j eq => Nat.add_left_cancel (Nat.cast_injective eq)) ?_
    intro i
    have hi : m ≤ m + b + i := by omega
    change P.eval _ = Q.eval _
    rw [← sub _ hi, ← ambient _ hi, hb _ (by omega), finrank_top]
  have equal : Module.finrank k (W d) = Module.finrank k (V d) :=
    Nat.cast_injective ((sub d hd).trans
      ((congrArg (fun p : Polynomial ℚ => p.eval (d : ℚ)) same).trans (ambient d hd).symm))
  have : Module.Finite k (V d) := Module.finite_of_finrank_pos (equal ▸ positive)
  exact Submodule.eq_top_of_finrank_eq equal

open HomogeneousSectionsH0 in
theorem forall_H0_twist_exists_of_forall_subsingleton_HSucc_of_maximal_growth
    (n m : ℕ) (hm : 1 ≤ m) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) k), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank k (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank k (piece J m)))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin
          (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (hvan : ∀ d : ℕ, m ≤ d → (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i)))
            :
    ∀ d : ℕ, m ≤ d →
      (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                rO
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart
                    ιk i ≤
                    ProjSpace.pullbackChart ιk i)
                  (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                    (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) := by
  classical
  intro d hd c hc
  by_cases zero : Module.finrank k (piece J m) = 0
  · exact (forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_finrank_piece_eq_zero
      n m k J zero Zk ιk hZ d hd).2 c hc
  have growth :=
    MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
      n m hm k J hJ hmax
  have positive : 0 < Module.finrank k (piece J d) := by
    clear hc c
    induction d, hd using Nat.le_induction with
    | base => exact Nat.pos_of_ne_zero zero
    | succ i hi ih =>
      rw [growth i hi]
      exact lt_of_le_of_lt (Nat.zero_le _)
        (Nat.macaulayPow_lt_macaulayPow_of_lt (hm.trans hi) ih)
  obtain ⟨Q, hQ⟩ := Nat.exists_polynomial_forall_eval_eq_of_forall_eq_macaulayPow
    (fun i => Module.finrank k (piece J i)) m hm growth
  obtain ⟨P, _, hP⟩ :=
    exists_polynomial_natDegree_le_forall_finrank_H0_twist_eq_of_forall_subsingleton_HSucc
      ιk m hvan
  choose sections formula _extra using fun i =>
    exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ιk i
  choose θ values using fun i => exists_theta_of_section_map ιk i (sections i) (formula i)
  have dim (i : ℕ) (hi : m ≤ i) :
      Module.finrank k (LinearMap.range (θ i)) = Module.finrank k (piece J i) := by
    have kernel : LinearMap.ker (θ i) =
        Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k i).subtype
          (J.restrictScalars k) := by
      ext F
      rw [LinearMap.mem_ker, theta_eq_zero_iff (θ i) (values i) F]
      exact (hZ i hi F.val (isHomogeneous_of_mem i F)).symm
    exact ((θ i).quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ kernel)).finrank_eq
  have full : LinearMap.range (θ d) = ⊤ := by
    refine fullFromTail (k := k) (V := fun i =>
      ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk i).H0 (stdCoverPullback ιk)))
      (fun i => LinearMap.range (θ i)) (P := Q) ?_ hP ?_ d hd ?_
    · intro i hi
      rw [dim i hi, hQ i hi]
    · obtain ⟨b, lift⟩ :=
        exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion ιk
      refine ⟨b, fun i hi => LinearMap.range_eq_top.mpr ?_⟩
      rintro ⟨y, hy⟩
      obtain ⟨F, hF, val⟩ := lift i hi y hy
      refine ⟨⟨F, (MvPolynomial.mem_homogeneousSubmodule i F).mpr hF⟩, ?_⟩
      apply Subtype.ext
      funext s
      apply twistObj.ext
      funext j
      exact (values i _ s j).trans (val s j).symm
    · rw [dim d hd]
      exact positive
  obtain ⟨F, eq⟩ := LinearMap.range_eq_top.mp full ⟨c, hc⟩
  refine ⟨F.val, isHomogeneous_of_mem d F, fun s j => ?_⟩
  have result := values d F s j
  rw [eq] at result
  exact result

end AlgebraicGeometry.ProjSpace
