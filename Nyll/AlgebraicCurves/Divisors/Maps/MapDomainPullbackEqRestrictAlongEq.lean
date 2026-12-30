/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

import Nyll.AlgebraicCurves.Divisors.Maps.MapFibers
import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-!
# Pullback compatibility detected on degree zero

Consider the difference of the two additive maps. On points this map is
constant, effective, and of nonpositive degree. Thus it vanishes. The
support of each reduced fibre then determines the restriction of its points.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_mapDomain_pullbackAlong_eq_and_restrictAlong_eq_of_degZero

open AlgebraicCurve

noncomputable section

namespace P2mSolDeuringCriterion

open Finsupp

section Finsupp

variable {X Y : Type*}

theorem mapDomain_apply_eq_sum [DecidableEq Y] (r : X → Y) (D : X →₀ ℤ) (y : Y) :
    mapDomain r D y = ∑ x ∈ D.support, if r x = y then D x else 0 := by
  by_cases hit : ∃ x, r x = y
  · obtain ⟨x, rfl⟩ := hit
    rw [Finsupp.mapDomain_apply_eq_sum, Finset.sum_filter]
  have off : y ∉ (mapDomain r D).support := by
    intro hy
    obtain ⟨x, _, eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact hit ⟨x, eq⟩
  rw [Finsupp.notMem_support_iff.mp off]
  exact (Finset.sum_eq_zero fun x _ => ite_eq_right (fun h => hit ⟨x, h⟩)).symm

theorem mapDomain_nonneg (r : X → Y) {D : X →₀ ℤ} (hD : ∀ x, 0 ≤ D x) (y : Y) :
    0 ≤ mapDomain r D y := by
  classical
  rw [mapDomain_apply_eq_sum, ← Finset.sum_filter]
  exact Finset.sum_nonneg fun i _ => hD i

theorem le_mapDomain_apply_self (r : X → Y) {D : X →₀ ℤ} (hD : ∀ x, 0 ≤ D x) (x : X) :
    D x ≤ mapDomain r D (r x) := by
  classical
  by_cases nz : D x = 0
  · exact nz.le.trans (mapDomain_nonneg r hD _)
  rw [Finsupp.mapDomain_apply_eq_sum]
  exact Finset.single_le_sum (f := fun a => D a) (fun a _ => hD a)
    (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr nz, rfl⟩)

end Finsupp

section Rational

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open Divisor_degree_mapDomain_filter_add_degree_mapDomain_filter_eq_degree_of_deg_eq_one.FibreDegree

private theorem effective_degree_pos (h1 : ∀ v : Place K F, v.deg = 1)
    {D : Divisor K F} (eff : ∀ v, 0 ≤ D v) (ne : D ≠ 0) : 0 < Divisor.degree D := by
  rw [Divisor.degree_sum]
  simp only [h1, Nat.cast_one, mul_one]
  refine Finset.sum_pos (fun v hv => lt_of_le_of_ne (eff v)
    (Ne.symm (Finsupp.mem_support_iff.mp hv))) ?_
  exact Finsupp.support_nonempty_iff.mpr ne

theorem eq_zero_of_nonneg_of_degree_eq_zero (h1 : ∀ v : Place K F, v.deg = 1)
    {D : Divisor K F} (hD : ∀ v, 0 ≤ D v) (hdeg : Divisor.degree D = 0) : D = 0 := by
  by_contra ne
  exact (effective_degree_pos h1 hD ne).ne hdeg.symm

theorem degree_mapDomain_eq {K' F' : Type*} [Field K'] [Field F'] [Algebra K' F']
    (h1 : ∀ v : Place K F, v.deg = 1) (h1' : ∀ w : Place K' F', w.deg = 1)
    (r : Place K F → Place K' F') (D : Divisor K F) :
    Divisor.degree (mapDomain r D) = Divisor.degree D := by
  rw [degree_eq_tmass h1', degree_eq_tmass h1, tmass_mapDomain]

end Rational

section Along

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)

omit [HasPrincipalDivisors K F'] in
include hφ in
theorem ramificationIndexAlong_pos (w : Place K F') : 0 < Place.ramificationIndexAlong φ w := by
  let : Algebra F F' := algebraAlong φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  exact w.ramificationIndex_pos (F := F)

theorem pullbackAlong_nonneg {D : Divisor K F} (hD : ∀ v, 0 ≤ D v) (w : Place K F') :
    0 ≤ Divisor.pullbackAlong φ hφ D w := by
  rw [Divisor.pullbackAlong_apply]
  exact mul_nonneg (by exact_mod_cast (ramificationIndexAlong_pos φ hφ w).le) (hD _)

theorem single_one_nonneg {X : Type*} (x : X) : ∀ x', 0 ≤ (single x (1 : ℤ)) x' := by
  exact (Finsupp.single_nonneg (i := x)).mpr (zero_le_one : (0 : ℤ) ≤ 1)

theorem pullbackAlong_single_nonneg (v : Place K F) (w : Place K F') :
    0 ≤ Divisor.pullbackAlong φ hφ (single v 1) w := by
  exact pullbackAlong_nonneg φ hφ (single_one_nonneg v) w

theorem pullbackAlong_single_apply_of_ne {v : Place K F} {w : Place K F'}
    (h : w.restrictAlong φ hφ ≠ v) : Divisor.pullbackAlong φ hφ (single v 1) w = 0 := by
  exact Divisor.pullbackAlong_apply_eq_zero (Finsupp.single_eq_of_ne h)

theorem pullbackAlong_single_apply_self (w : Place K F') :
    Divisor.pullbackAlong φ hφ (single (w.restrictAlong φ hφ) 1) w
      = Place.ramificationIndexAlong φ w := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  exact (Divisor.pullback_single_apply_of_restrict_eq (F := F) (w := w) rfl 1).trans
    (one_mul _)

omit [HasPrincipalDivisors K F'] in
theorem inertiaDegAlong_eq_one
    (h1F' : ∀ w : Place K F', w.deg = 1) (w : Place K F') :
    (w.inertiaDegAlong φ hφ : ℤ) = 1 := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  change (w.inertiaDeg F : ℤ) = 1
  rw [w.inertiaDeg_eq_one_of_deg_eq_one (h1F' w), Nat.cast_one]

omit [HasPrincipalDivisors K F'] in
private theorem push_as_map
    (h1F' : ∀ w : Place K F', w.deg = 1) (D : Divisor K F') :
    Divisor.pushforwardAlong φ hφ D = mapDomain (Place.restrictAlong φ hφ) D := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, mapDomain_zero]
  | add A B ha hb => rw [map_add, mapDomain_add, ha, hb]
  | single w n =>
    rw [Divisor.pushforwardAlong_single, mapDomain_single, show (w.inertiaDegAlong φ hφ : ℤ) = 1
      from inertiaDegAlong_eq_one φ hφ h1F' w, mul_one]

end Along

section Engine

variable {K F₁ F₂ : Type*} [Field K] [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
variable {k C₁ C₂ : Type*} [Field k] [Field C₁] [Field C₂] [Algebra k C₁] [Algebra k C₂]
variable [HasPrincipalDivisors K F₂] [HasPrincipalDivisors k C₂]
variable (φ : F₁ →ₐ[K] F₂) (hφ : φ.toRingHom.IsIntegral)
variable (φb : C₁ →ₐ[k] C₂) (hφb : φb.toRingHom.IsIntegral)
variable (r₁ : Place K F₁ → Place k C₁) (r : Place K F₂ → Place k C₂)

/-- Difference of the two composites on divisors. -/
def discrepancy : Divisor K F₁ →+ Divisor k C₂ :=
  (mapDomain.addMonoidHom r).comp (Divisor.pullbackAlong φ hφ) -
    (Divisor.pullbackAlong φb hφb).comp (mapDomain.addMonoidHom r₁)

/-- Discrepancy on the divisor of a single place. -/
def defect (v : Place K F₁) : Divisor k C₂ :=
  mapDomain r (Divisor.pullbackAlong φ hφ (single v 1)) -
    Divisor.pullbackAlong φb hφb (single (r₁ v) 1)

theorem discrepancy_point (v : Place K F₁) :
    discrepancy φ hφ φb hφb r₁ r (single v 1) = defect φ hφ φb hφb r₁ r v := by
  simp only [defect, discrepancy, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    mapDomain.addMonoidHom_apply, mapDomain_single]

theorem defect_eq
    (h1F₁ : ∀ v : Place K F₁, v.deg = 1)
    (hcompat : ∀ D : Divisor K F₁, D ∈ Divisor.degZero (K := K) (F := F₁) →
      mapDomain r (Divisor.pullbackAlong φ hφ D) =
        Divisor.pullbackAlong φb hφb (mapDomain r₁ D))
    (v v' : Place K F₁) :
    defect φ hφ φb hφb r₁ r v = defect φ hφ φb hφb r₁ r v' := by
  apply sub_eq_zero.mp
  rw [← discrepancy_point, ← discrepancy_point, ← map_sub]
  have sameDegree : Divisor.degree (single v 1) = Divisor.degree (single v' 1) := by
    rw [Divisor.degree_single, Divisor.degree_single, h1F₁, h1F₁]
  exact sub_eq_zero.mpr (hcompat _ (Divisor.mem_degZero.mpr
    ((map_sub Divisor.degree _ _).trans (sub_eq_zero.mpr sameDegree))))

theorem defect_nonneg
    (h1F₁ : ∀ v : Place K F₁, v.deg = 1)
    (hcompat : ∀ D : Divisor K F₁, D ∈ Divisor.degZero (K := K) (F := F₁) →
      mapDomain r (Divisor.pullbackAlong φ hφ D) =
        Divisor.pullbackAlong φb hφb (mapDomain r₁ D))
    (hnc : ∀ v : Place K F₁, ∃ v' : Place K F₁, r₁ v' ≠ r₁ v)
    (v : Place K F₁) (Y : Place k C₂) : 0 ≤ defect φ hφ φb hφb r₁ r v Y := by
  have avoid : ∃ u, Y.restrictAlong φb hφb ≠ r₁ u := by
    by_contra! all
    obtain ⟨u, ne⟩ := hnc v
    exact ne ((all u).symm.trans (all v))
  obtain ⟨u, hu⟩ := avoid
  rw [defect_eq φ hφ φb hφb r₁ r h1F₁ hcompat v u, defect, sub_apply,
    pullbackAlong_single_apply_of_ne φb hφb hu, sub_zero]
  exact mapDomain_nonneg r (pullbackAlong_single_nonneg φ hφ u) Y

theorem defect_eq_zero
    (h1F₁ : ∀ v : Place K F₁, v.deg = 1) (h1F₂ : ∀ W : Place K F₂, W.deg = 1)
    (h1C₂ : ∀ Y : Place k C₂, Y.deg = 1)
    (hcompat : ∀ D : Divisor K F₁, D ∈ Divisor.degZero (K := K) (F := F₁) →
      mapDomain r (Divisor.pullbackAlong φ hφ D) =
        Divisor.pullbackAlong φb hφb (mapDomain r₁ D))
    (hdeg : ∀ v : Place K F₁,
      Divisor.degree (Divisor.pullbackAlong φ hφ (single v 1)) ≤
        Divisor.degree (Divisor.pullbackAlong φb hφb (single (r₁ v) 1)))
    (hnc : ∀ v : Place K F₁, ∃ v' : Place K F₁, r₁ v' ≠ r₁ v)
    (v : Place K F₁) : defect φ hφ φb hφb r₁ r v = 0 := by
  by_contra ne
  have pos := effective_degree_pos h1C₂
    (defect_nonneg φ hφ φb hφb r₁ r h1F₁ hcompat hnc v) ne
  rw [defect, map_sub, degree_mapDomain_eq h1F₂ h1C₂, sub_pos] at pos
  exact (hdeg v).not_gt pos

theorem _root_.AlgebraicCurve.Divisor.mapDomain_pullbackAlong_eq_and_restrictAlong_eq_of_degZero
    (h1F₁ : ∀ v : Place K F₁, v.deg = 1) (h1F₂ : ∀ W : Place K F₂, W.deg = 1)
    (h1C₂ : ∀ Y : Place k C₂, Y.deg = 1)
    (hcompat : ∀ D : Divisor K F₁, D ∈ Divisor.degZero (K := K) (F := F₁) →
      mapDomain r (Divisor.pullbackAlong φ hφ D) =
        Divisor.pullbackAlong φb hφb (mapDomain r₁ D))
    (hdeg : ∀ v : Place K F₁,
      Divisor.degree (Divisor.pullbackAlong φ hφ (single v 1)) ≤
        Divisor.degree (Divisor.pullbackAlong φb hφb (single (r₁ v) 1)))
    (hnc : ∀ v : Place K F₁, ∃ v' : Place K F₁, r₁ v' ≠ r₁ v) :
    (∀ D : Divisor K F₁, mapDomain r (Divisor.pullbackAlong φ hφ D) =
        Divisor.pullbackAlong φb hφb (mapDomain r₁ D)) ∧
    (∀ W : Place K F₂, (r W).restrictAlong φb hφb = r₁ (W.restrictAlong φ hφ)) ∧
    (∀ D : Divisor K F₂, mapDomain r₁ (Divisor.pushforwardAlong φ hφ D) =
        Divisor.pushforwardAlong φb hφb (mapDomain r D)) := by
  have vanishes (D : Divisor K F₁) : discrepancy φ hφ φb hφb r₁ r D = 0 := by
    induction D using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add A B ha hb => rw [map_add, ha, hb, add_zero]
    | single v n =>
      rw [← Finsupp.smul_single_one v n, map_zsmul, discrepancy_point]
      exact (congrArg (fun d : Divisor k C₂ => n • d)
        (defect_eq_zero φ hφ φb hφb r₁ r h1F₁ h1F₂ h1C₂ hcompat hdeg hnc v)).trans (smul_zero n)
  have pull (D : Divisor K F₁) : mapDomain r (Divisor.pullbackAlong φ hφ D) =
      Divisor.pullbackAlong φb hφb (mapDomain r₁ D) := sub_eq_zero.mp (vanishes D)
  have square (W : Place K F₂) : (r W).restrictAlong φb hφb = r₁ (W.restrictAlong φ hφ) := by
    let v := W.restrictAlong φ hφ
    have positive : 0 < Divisor.pullbackAlong φ hφ (single v 1) W := by
      rw [show v = W.restrictAlong φ hφ from rfl, pullbackAlong_single_apply_self]
      exact_mod_cast ramificationIndexAlong_pos φ hφ W
    have image := positive.trans_le
      (le_mapDomain_apply_self r (pullbackAlong_single_nonneg φ hφ v) W)
    rw [pull, mapDomain_single] at image
    by_contra miss
    exact image.ne' (pullbackAlong_single_apply_of_ne φb hφb miss)
  refine ⟨pull, square, fun D => ?_⟩
  rw [push_as_map φ hφ h1F₂, push_as_map φb hφb h1C₂,
    ← mapDomain_comp, ← mapDomain_comp]
  exact congrArg (fun g : Place K F₂ → Place k C₁ => mapDomain g D) (funext square).symm

end Engine

end P2mSolDeuringCriterion

end

end Divisor_mapDomain_pullbackAlong_eq_and_restrictAlong_eq_of_degZero
end AlgebraicCurves.Divisors.Proofs
end ProofImplementation
