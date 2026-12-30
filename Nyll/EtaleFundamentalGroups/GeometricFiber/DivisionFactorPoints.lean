/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantDivisionSections
public import Nyll.ProCGroups.Abelian.FullTateDivisionSheets

/-!
# Points on the finite étale factor of multiplication

A label of the unit fibre specifies exactly the image of any geometric
torsion point with this label. Conversely every point of the unit fibre
occurs when the labels exhaust the prescribed constant group.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra ProCGroups

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable {G : RelativeGroupLaw R f} {m : ℕ+} {C : Type u} [AddCommGroup C]
variable {π : G.schemeKer m ⟶ Spec (.of (Multiplicative C → R))}
variable (A : G.ConstantMultiplicationFactor m (Spec.algebraMap R (Multiplicative C → R)) π)
variable (hc : G.IsCommutative) (T : Type u) [Field T] [Algebra R T]

local notation "M" => G.AlgPoints hc T
local notation "t" => Spec.algebraMap R T
local notation "e" => Subtype.val (G.one (𝟙 (Spec (CommRingCat.of R))))
local notation "Y" => SchemeHomOver t (A.r ≫ f)

/-- The image of an arbitrary geometric point under the quotient map. -/
def factorPoint (x : M) : Y := NeronModelInfra.schemeHomOverComp (AlgPoints.toPoint x) A.q

/-- The image of an arbitrary geometric point under the étale projection. -/
def projectionPoint (y : Y) : M :=
  AlgPoints.ofPoint (NeronModelInfra.schemeHomOverComp y
    (⟨A.r, rfl⟩ : SchemeHomOver (A.r ≫ f) f))

omit [AddCommGroup C] in
/-- The two maps on geometric points compose to multiplication by m. -/
theorem projectionPoint_factorPoint (x : M) :
    A.projectionPoint hc T (A.factorPoint hc T x) = (m : ℕ) • x := by
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  change ((AlgPoints.toPoint x).val ≫ A.q.val) ≫ A.r = _
  rw [Category.assoc, A.comp_eq, AlgPoints.toPoint_nsmul, G.nsmul_point_coe]

/-- The actual geometric fibre of the étale projection. -/
abbrev factorFiber (z : M) := {y : Y // A.projectionPoint hc T y = z}

/-- The quotient map takes a division point to a point of the étale fibre. -/
def divisionPoint {z : M} (x : FullTateModule.divisionFiber m z) : A.factorFiber hc T z :=
  ⟨A.factorPoint hc T x.val, (A.projectionPoint_factorPoint hc T x.val).trans x.property⟩

variable (s : torsionLevel (G.AlgPoints hc T) m →+ C)
variable (hs : ∀ x : torsionLevel (G.AlgPoints hc T) m,
  ((G.torsionLevelEquivAlgSchemeKerPoints hc T m x).val ≫ A.unitMap) ≫ A.unitIso.hom =
    constantDivisionSection R T (s x))

include hs in
/-- On the unit fibre the specified label is the coordinate of the
actual point of the factor, via the given isomorphism of its kernel. -/
theorem factorPoint_torsion (x : torsionLevel M m) :
    (A.factorPoint hc T x.val).val =
      (constantDivisionSection R T (s x) ≫ A.unitIso.inv) ≫ pullback.fst A.r e := by
  rw [← hs, Category.assoc _ A.unitIso.hom, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, ← A.unitPullback.w, ← Category.assoc,
    G.torsionLevelEquivAlgSchemeKerPoints_comp_fst]
  rfl

include hs in
/-- Two geometric torsion points have equal images exactly when their
prescribed finite labels are equal. -/
theorem factorPoint_torsion_eq_iff (x y : torsionLevel M m) :
    A.factorPoint hc T x.val = A.factorPoint hc T y.val ↔ s x = s y := by
  have : Mono (e ≫ f) := by rw [(G.one (𝟙 _)).property]; infer_instance
  have : Mono e := mono_of_mono e f
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [A.factorPoint_torsion hc T s hs x, A.factorPoint_torsion hc T s hs y] at h'
    apply constantDivisionSection_injective R T
    exact (cancel_mono A.unitIso.inv).mp ((cancel_mono (pullback.fst A.r e)).mp h')
  · intro h
    apply Subtype.ext
    rw [A.factorPoint_torsion hc T s hs x, A.factorPoint_torsion hc T s hs y, h]

include hs in
/-- Every geometric point of the unit fibre is the image of a torsion
point when the chosen labels exhaust the constant target. -/
theorem exists_factorPoint_torsion [Finite C] (hsurj : Function.Surjective s)
    (y : Y) (hy : A.projectionPoint hc T y = 0) :
    ∃ x : torsionLevel M m, A.factorPoint hc T x.val = y := by
  have he : y.val ≫ A.r = t ≫ e := by
    have hu := congrArg Subtype.val (G.one_natural (𝟙 _) t t (Category.comp_id _))
    exact (congrArg (fun x : M => (AlgPoints.toPoint x).val) hy).trans hu.symm
  let b := pullback.lift y.val t he
  have hb : (b ≫ A.unitIso.hom) ≫ Spec.algebraMap R (Multiplicative C → R) = t := by
    rw [Category.assoc, A.unitIso_over]
    exact pullback.lift_snd _ _ _
  obtain ⟨c, hc'⟩ := exists_constantDivisionSection R T _ hb
  obtain ⟨x, rfl⟩ := hsurj c
  refine ⟨x, Subtype.ext ?_⟩
  rw [A.factorPoint_torsion hc T s hs x, ← hc', Category.assoc _ A.unitIso.hom,
    Iso.hom_inv_id, Category.comp_id]
  exact pullback.lift_fst _ _ _

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
