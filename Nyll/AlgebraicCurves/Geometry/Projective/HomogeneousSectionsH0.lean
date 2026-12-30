/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0
public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum

/-!
# Homogeneous sections in degree-zero Cech cohomology

A specified section map supplies the cocycle by restriction to the original
standard cover. The construction retains that map; it makes no further choice.
-/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO rO_bijective_of_le_le)

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace.HomogeneousSectionsH0

variable {n : ℕ} {k : Type u} [CommRing k] {Zk : Scheme.{u}}
  (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ιk] (d : ℕ)

/-- The actual homogeneous fraction viewed on the pulled-back coordinate chart. -/
noncomputable def chartVal (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d) (i : Fin (n
  + 1)) :
    Γ(Zk, ProjSpace.pullbackChart ιk i) :=
  HomogeneousChartSections.pullAway ιk i (HomogeneousChartSections.frac d
    ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ i)

/-- Membership in the degree piece supplies its homogeneity proof. -/
theorem isHomogeneous_of_mem (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) :
    (F : MvPolynomial (Fin (n + 1)) k).IsHomogeneous d :=
  (MvPolynomial.mem_homogeneousSubmodule d _).mp F.property

/-- The degree-zero index of the specified standard coordinate chart. -/
def vertex (i : Fin (n + 1)) : (ProjSpace.stdCoverPullback ιk).Idx 0 :=
  ⟨fun _ => ULift.up i, by intro a b h; omega⟩

/-- A standard chart lies in the intersection indexed by its vertex. -/
theorem chart_le_inter_vertex (i : Fin (n + 1)) :
    ProjSpace.pullbackChart ιk i ≤ (ProjSpace.stdCoverPullback ιk).inter (vertex ιk i) ⊓
      ProjSpace.pullbackChart ιk i :=
  le_inf (le_iInf fun _ => le_rfl) le_rfl

/-- Restrict the given section map to an H0-valued map with the same chart values. -/
theorem exists_theta_of_section_map
    (θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
      ProjSpace.twistObj (ιk ≫ ProjSpace.π k n) ιk d ⊤)
    (hθ : ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d)
      (i : Fin (n + 1)),
      (θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩).val i =
        rO
          (inf_le_right : (⊤ : Zk.Opens) ⊓ ProjSpace.pullbackChart ιk i ≤
            ProjSpace.pullbackChart ιk i)
          (chartVal ιk d F hF i)) :
    ∃ Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
        ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk)),
      ∀ (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d))
        (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
        ((Θ F : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).cochain (ProjSpace.stdCoverPullback
          ιk) 0) s).val i =
          rO
            (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i
              ≤ ProjSpace.pullbackChart ιk i)
            (chartVal ιk d F (isHomogeneous_of_mem d F) i) := by
  let p := ιk ≫ ProjSpace.π k n
  let K := stdCoverPullback ιk
  refine ⟨(Scheme.Modules.presheafAugmentation p (twist p ιk d) K).comp θ,
    fun F s i => ?_⟩
  change ((twist p ιk d).res (le_top : K.inter s ≤ ⊤) (θ F)).val i = _
  rw [twist_res_val]
  exact (congrArg (rO (inf_le_inf_right (pullbackChart ιk i)
    (le_top : K.inter s ≤ ⊤))) (hθ F.val (isHomogeneous_of_mem d F) i)).trans
      (rO_rO _ _ _)

variable {ιk d}

/-- A cocycle with the specified chart formula vanishes exactly on all chart values. -/
theorem theta_eq_zero_iff
    (Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
        ↥((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).H0 (ProjSpace.stdCoverPullback ιk)))
    (hΘ : ∀ (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d))
        (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
        ((Θ F : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d).cochain (ProjSpace.stdCoverPullback
          ιk) 0) s).val i =
          rO
            (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i
              ≤ ProjSpace.pullbackChart ιk i)
            (chartVal ιk d F (isHomogeneous_of_mem d F) i))
    (F : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d)) :
    Θ F = 0 ↔ ∀ i : Fin (n + 1), chartVal ιk d F (isHomogeneous_of_mem d F) i = 0 := by
  refine ⟨fun h i => ?_, fun h => Subtype.ext (funext fun s =>
    twistObj.ext (funext fun i => (hΘ F s i).trans (by rw [h i, map_zero] ; rfl)))⟩
  have e := hΘ F (vertex ιk i) i
  rw [h] at e
  apply (rO_bijective_of_le_le inf_le_right (chart_le_inter_vertex ιk i)).injective
  rw [map_zero]
  exact e.symm

end AlgebraicGeometry.ProjSpace.HomogeneousSectionsH0
