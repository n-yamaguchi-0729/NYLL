/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections

/-! # Vanishing from a zero graded piece -/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO)

namespace AlgebraicGeometry

open CategoryTheory MvPolynomial HilbertFunctor ProjSpace ProjSpace.HomogeneousChartSections

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem all_mem_of_zero {n m : ℕ} {k : Type} [Field k]
    {J : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : Module.finrank k (piece J m) = 0)
    (p : ↥(homogeneousSubmodule (Fin (n + 1)) k m)) : p.val ∈ J := by
  have : Subsingleton (piece J m) := Module.finrank_zero_iff.mp h
  exact (Submodule.Quotient.mk_eq_zero (p := relations J m) (x := p)).mp
    (Subsingleton.elim (Submodule.Quotient.mk p : piece J m) 0)

theorem ProjSpace.forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_finrank_piece_eq_zero
    (n m : ℕ) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k)) (hJ0 : Module.finrank k (piece J m) = 0)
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
                    den_mem := ⟨d, rfl⟩ }))) = 0))) :
    ∀ d : ℕ, m ≤ d →
      (∀ i : ℕ, Subsingleton
          ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧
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
  have all (p : ↥(homogeneousSubmodule (Fin (n + 1)) k m)) :
      p.val ∈ J := all_mem_of_zero hJ0 p
  have trivial (i : Fin (n + 1)) :
      (1 : Γ(Zk, pullbackChart ιk i)) = 0 := by
    let p : ↥(homogeneousSubmodule (Fin (n + 1)) k m) :=
      ⟨MvPolynomial.X i ^ m, (mem_homogeneousSubmodule m _).mpr (isHomogeneous_X_pow i m)⟩
    have eq : frac m p i = 1 := by
      apply HomogeneousLocalization.val_injective
      rw [val_frac, HomogeneousLocalization.val_one]
      exact Localization.mk_self
        (S := Submonoid.powers (MvPolynomial.X i : MvPolynomial _ k))
        ⟨MvPolynomial.X i ^ m, ⟨m, rfl⟩⟩
    have vanish : pullAway ιk i (frac m p i) = 0 :=
      (hZ m le_rfl _ (isHomogeneous_X_pow i m)).mp (all p) i
    rw [eq, pullAway_eq, map_one, map_one] at vanish
    exact vanish
  have collapse (U : Zk.Opens) (i : Fin (n + 1)) :
      Subsingleton Γ(Zk, U ⊓ pullbackChart ιk i) := by
    let r := rO (inf_le_right : U ⊓ pullbackChart ιk i ≤ pullbackChart ιk i)
    exact subsingleton_iff_zero_eq_one.mp
      ((map_zero r).symm.trans ((congrArg r (trivial i).symm).trans (map_one r)))
  intro d _
  let T := twist (ιk ≫ ProjSpace.π k n) ιk d
  let S := stdCoverPullback ιk
  have obj (U : Zk.Opens) : Subsingleton (T.obj U) :=
    ⟨fun x y => twistObj.ext (funext fun i => (collapse U i).elim _ _)⟩
  refine ⟨fun j => ?_, fun c _ => ⟨0, isHomogeneous_zero _ _ _,
    fun s i => (collapse (S.inter s) i).elim _ _⟩⟩
  have : Subsingleton (T.cochain S (j + 1)) :=
    ⟨fun x y => funext fun s => (obj (S.inter s)).elim _ _⟩
  change Subsingleton (T.HSucc S j)
  infer_instance

end AlgebraicGeometry
