/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Topology.JacobsonSpace

/-! # Stabilizers with affine complement

The closure of the stabilizer cannot meet the boundary. A closed point
in their intersection would give a division map carrying the closure to
the boundary and that same point to the identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))

/-- A closed subset of a proper scheme over a field lying in an affine chart
has finitely many points. -/
theorem finite_in_chart [IsProper t] {W : Set X} (hw : IsClosed W) {V : X.Opens}
    (hv : IsAffineOpen V) (incl : W ⊆ V) : W.Finite := by
  let J := IdealSheafData.vanishingIdeal (X := X) ⟨W, hw⟩
  have image : Set.range J.subschemeι = W :=
    J.range_subschemeι.trans (IdealSheafData.coe_support_vanishingIdeal ⟨W, hw⟩)
  have full : J.subschemeι ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    intro y _
    exact incl (image ▸ Set.mem_range_self y)
  have affine : IsAffine J.subscheme := by
    have top : IsAffineOpen (⊤ : J.subscheme.Opens) := full ▸ hv.preimage J.subschemeι
    have : IsAffine (⊤ : J.subscheme.Opens) := top
    exact IsAffine.of_isIso J.subscheme.topIso.inv
  have : IsFinite (J.subschemeι ≫ t) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, isAffineHom_of_isAffine _⟩
  have points := (J.subschemeι ≫ t).finite_preimage_singleton (IsLocalRing.closedPoint k)
  have : Finite J.subscheme := Set.finite_univ_iff.mp
    (points.subset fun _ _ => Subsingleton.elim _ _)
  exact image ▸ Set.finite_range J.subschemeι

section

variable {t} [GrpObj (Over.mk t)]

private abbrev TestPoint (t : X ⟶ Spec (.of k)) :=
  Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk t

private def value (x : TestPoint t) : X := x.left (IsLocalRing.closedPoint k)

private def divide (z : TestPoint t) : Over.mk t ⟶ Over.mk t :=
  (CartesianMonoidalCategory.toUnit _ ≫ z) / 𝟙 _

private theorem divide_eval (z x : TestPoint t) :
    (divide z).left (value x) = value (z / x) := by
  change value (x ≫ divide z) = _
  rw [divide, GrpObj.comp_div, Category.comp_id, ← Category.assoc,
    show x ≫ CartesianMonoidalCategory.toUnit (Over.mk t) = 𝟙 _ from
      Subsingleton.elim _ _, Category.id_comp]

private theorem avoids [IsAlgClosed k] [IsProper t] {Z : Set X} (hz : IsClosed Z)
    (outside : value (1 : TestPoint t) ∉ Z) (H : Set (TestPoint t))
    (stable : ∀ x ∈ H, ∀ z : TestPoint t, value (z * x) ∈ Z → value z ∈ Z) :
    closure (value '' H) ⊆ Zᶜ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace t
  intro p hp hz'
  obtain ⟨q, ⟨hc, hq⟩, closed⟩ := nonempty_inter_closedPoints
    (Z := closure (value '' H) ∩ Z) ⟨p, hp, hz'⟩ (isClosed_closure.inter hz).isLocallyClosed
  let e := mem_closedPoints_iff.mp closed
  let z : TestPoint t :=
    Over.homMk (pointOfClosedPoint t q e) (pointOfClosedPoint_comp t q e)
  have zq : value z = q := pointOfClosedPoint_apply t q e _
  have incl : closure (value '' H) ⊆ ((divide z).left : X ⟶ X) ⁻¹' Z := by
    refine closure_minimal ?_ (hz.preimage (divide z).left.continuous)
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, divide_eval]
    apply stable x hx
    rwa [div_mul_cancel, zq]
  have bad := incl (show value z ∈ closure (value '' H) from zq.symm ▸ hc)
  rw [Set.mem_preimage, divide_eval, div_self'] at bad
  exact outside bad

end

theorem finite_setOf_forall_mem_iff_mul_mem_of_isClosed_of_compl_subset_of_isAffineOpen
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsProper t] [GrpObj (Over.mk t)]
    (Z : Set X) (hZ : IsClosed Z) (U : X.Opens) (hU : IsAffineOpen U) (hZU : Zᶜ ⊆ (U : Set X))
    (he : (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t).left (IsLocalRing.closedPoint k)
      ∉ Z) :
    Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t |
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t,
        z.left (IsLocalRing.closedPoint k) ∈ Z ↔ (z * x).left (IsLocalRing.closedPoint k) ∈ Z} := by
  let H := {x : TestPoint t | ∀ z : TestPoint t, value z ∈ Z ↔ value (z * x) ∈ Z}
  have disj := avoids (t := t) hZ he H (fun x hx z => (hx z).mpr)
  have fin := finite_in_chart t isClosed_closure hU (disj.trans hZU)
  have inj : Function.Injective (value (t := t)) := by
    intro x y h
    apply Over.OverMorphism.ext
    exact ext_of_apply_closedPoint_eq (f := x.left) (g := y.left) t (Over.w x) (Over.w y) h
  exact (fin.subset subset_closure).of_finite_image inj.injOn

end AlgebraicGeometry.Scheme
