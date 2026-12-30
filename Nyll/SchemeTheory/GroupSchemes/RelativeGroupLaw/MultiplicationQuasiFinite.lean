/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.JacobsonSpace
import Nyll.SchemeTheory.Etale.FiniteGeometricPoints
import Nyll.SchemeTheory.LocalGeometry.Points
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteFibre

/-! # Quasi-finiteness of multiplication from finite geometric torsion -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

private theorem finite_geometricLifts_schemeNsmul (L : RelativeGroupLaw k f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    {K : Type u} [Field K] {t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
    (n : ℕ) (hfin : (L.torsionSubset t n).Finite) (y : SchemeHomOver t f) :
    Finite {z : Spec (CommRingCat.of K) ⟶ G // z ≫ L.schemeNsmul n = y.val} := by
  let : CommGroup (SchemeHomOver t f) := { L.pointGroup t with mul_comm := hcomm t }
  let p : SchemeHomOver t f →* SchemeHomOver t f := powMonoidHom n
  have hp (x : SchemeHomOver t f) : p x = L.nsmul t n x :=
    L.pointGroup_pow_eq_nsmul t x n
  have hker : (p.ker : Set (SchemeHomOver t f)).Finite := by
    change {z | p z = 1}.Finite
    simp_rw [hp]
    exact hfin
  have hfib : (p ⁻¹' {y}).Finite := by
    by_cases hy : y ∈ Set.range p
    · obtain ⟨z, rfl⟩ := hy
      have : Finite p.ker := hker.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv p.ker (p.fiberEquivKer z).symm)
    · rw [Set.preimage_singleton_eq_empty.mpr hy]
      exact Set.finite_empty
  have : Finite (p ⁻¹' {y}) := hfib.to_subtype
  let liftPoint : {z : Spec (CommRingCat.of K) ⟶ G // z ≫ L.schemeNsmul n = y.val} →
      (p ⁻¹' {y} : Set (SchemeHomOver t f)) := fun z => by
    have hz : z.val ≫ f = t := by
      conv => lhs; rhs; rw [← L.schemeNsmul_over n]
      rw [← Category.assoc, z.property]
      exact y.property
    refine ⟨⟨z.val, hz⟩, ?_⟩
    change p ⟨z.val, hz⟩ = y
    rw [hp]
    exact Subtype.ext ((L.nsmul_point_coe n ⟨z.val, hz⟩).trans z.property)
  apply Finite.of_injective liftPoint
  intro z z' hz
  exact Subtype.ext (congrArg (fun w : (p ⁻¹' {y} : Set (SchemeHomOver t f)) => w.val.val) hz)

/-- Finite geometric torsion implies local quasi-finiteness of
multiplication by the same integer. -/
theorem locallyQuasiFinite_schemeNsmul_of_finite_torsionSubset
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (n : ℕ)
    (hfin : (L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap k K))) n).Finite) :
    LocallyQuasiFinite (L.schemeNsmul n) := by
  let h := L.schemeNsmul n
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : LocallyOfFiniteType h := by
    have : LocallyOfFiniteType (h ≫ f) := (L.schemeNsmul_over n).symm ▸
      (inferInstance : LocallyOfFiniteType f)
    exact locallyOfFiniteType_of_comp h f
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have hclosed : closedPoints G ⊆ (h.quasiFiniteLocus : Set G) := by
    intro x hx
    have hx' : IsClosed ({h x} : Set G) :=
      mem_closedPoints_iff.mp (Scheme.Hom.closedPoints_subset_preimage_closedPoints h hx)
    obtain ⟨y, hy, hyx⟩ :=
      Scheme.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton f K (h x) hx'
    let p := pullback.snd h y
    have : LocallyOfFiniteType p := inferInstance
    have : Finite {z : Spec (CommRingCat.of K) ⟶ G // z ≫ h = y} :=
      finite_geometricLifts_schemeNsmul L hcomm (t := t) n hfin ⟨y, hy⟩
    have hclosedFinite : (closedPoints ↥(Limits.pullback h y)).Finite := Set.finite_coe_iff.mp
      (Finite.of_equiv _ ((h.geometricLiftEquivFiberSection y).trans (pointEquivClosedPoint p)))
    have : JacobsonSpace ↥(Limits.pullback h y) := LocallyOfFiniteType.jacobsonSpace p
    have hsetClosed : IsClosed (closedPoints ↥(Limits.pullback h y)) := by
      rw [← Set.biUnion_of_singleton (closedPoints ↥(Limits.pullback h y))]
      exact hclosedFinite.isClosed_biUnion fun _ hz => mem_closedPoints_iff.mp hz
    have hfull : closedPoints ↥(Limits.pullback h y) = Set.univ := hsetClosed.closure_eq.symm.trans
      (closure_closedPoints (X := ↥(Limits.pullback h y)))
    have : Finite ↥(Limits.pullback h y) := Set.finite_univ_iff.mp (hfull ▸ hclosedFinite)
    have hfiber : (h ⁻¹' {h x}).Finite := by
      refine (Set.finite_range (pullback.fst h y)).subset ?_
      rw [Scheme.Pullback.range_fst]
      intro z hz
      change h z = h x at hz
      exact ⟨IsLocalRing.closedPoint K, hyx.trans hz.symm⟩
    exact Scheme.Hom.mem_quasiFiniteLocus.mpr
      (quasiFiniteAt_of_finite_preimage h (h x) hfiber x rfl).2
  change LocallyQuasiFinite h
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_iff_forall.mpr fun x => ?_
  by_contra hx
  obtain ⟨z, hz, hzClosed⟩ := nonempty_inter_closedPoints ⟨x, hx⟩
    h.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  exact hz (hclosed hzClosed)

end GoodReductionJacobian.RelativeGroupLaw
