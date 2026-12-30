/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.GenericComplementPuncture
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Closure
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.NormNum
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

/-!
# Codimension-one points of a dense-open boundary

A point with one-dimensional stalk outside a dense open in a locally
Noetherian scheme is a generic point of that open's complement. Indeed,
in an affine neighbourhood every proper generization has coheight zero,
so it is a generic point and belongs to the dense open.

Consequently the actual pullback of the dense open to this stalk is its
punctured spectrum. This supplies the generic-boundary hypothesis needed
for the DVR extension step in Stacks Project, Lemma 58.31.2:
https://stacks.math.columbia.edu/tag/0H2W

Neither regularity nor an assumed extension of a cover is used here.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

/-- Every proper generization of a point with one-dimensional stalk belongs
to any dense open that omits that point. The proof is affine-local, so the
ambient scheme need only be locally Noetherian. -/
theorem mem_dense_open_of_specializes_of_stalk_dimension_one
    {X : Scheme.{u}} [IsLocallyNoetherian X] (U : X.Opens)
    (hU : Dense (U : Set X)) (x : X)
    (hdim : ringKrullDim (X.presheaf.stalk x) = (1 : WithBot ℕ∞))
    (y : X) (hyx : y ⤳ x) (hne : y ≠ x) : y ∈ U := by
  obtain ⟨A, hA, hxA, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.Opens)) (x := x) (by trivial)
  have : IsNoetherianRing Γ(X, A) :=
    IsLocallyNoetherian.component_noetherian ⟨A, hA⟩
  have : NoetherianSpace A.toScheme := noetherianSpace_of_isAffineOpen A hA
  let xA : A.toScheme := ⟨x, hxA⟩
  let yA : A.toScheme := ⟨y, hyx.mem_open A.isOpen hxA⟩
  let UA : A.toScheme.Opens := A.ι ⁻¹ᵁ U
  have hUA : Dense (UA : Set A.toScheme) :=
    hU.preimage A.ι.isOpenEmbedding.isOpenMap
  have hxy : xA < yA := by
    refine ⟨(subtype_specializes_iff yA xA).mpr hyx, ?_⟩
    intro h
    have hxy' : x ⤳ y := (subtype_specializes_iff xA yA).mp h
    exact hne (hyx.antisymm hxy').eq
  have hxheight : Order.coheight xA = (1 : ℕ∞) := by
    apply WithBot.coe_eq_coe.mp
    calc
      ((Order.coheight xA : ℕ∞) : WithBot ℕ∞) =
          ((Order.coheight x : ℕ∞) : WithBot ℕ∞) :=
        congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞))
          (coheight_eq_of_isOpenImmersion (x := xA) A.ι).symm
      _ = ringKrullDim (X.presheaf.stalk x) :=
        (ringKrullDim_stalk_eq_coheight x).symm
      _ = ((1 : ℕ∞) : WithBot ℕ∞) := hdim
  have hyheight : Order.coheight yA = 0 := by
    refine le_antisymm ?_ zero_le
    apply (ENat.add_le_add_iff_right ENat.one_ne_top).mp
    rw [zero_add]
    exact (Order.coheight_add_one_le hxy).trans_eq hxheight
  exact AlgebraicGeometry.mem_of_mem_genericPoints_of_dense UA hUA (x := yA)
    ((AlgebraicGeometry.mem_genericPoints_iff_isMax A.toScheme yA).mpr
      (Order.coheight_eq_zero.mp hyheight))

/-- A codimension-one boundary point of a dense open is a generic point of
an irreducible component of the complement. No regularity is required. -/
theorem mem_genericPoints_complement_of_stalk_dimension_one
    {X : Scheme.{u}} [IsLocallyNoetherian X] (U : X.Opens)
    (hU : Dense (U : Set X)) (x : X) (hx : x ∉ U)
    (hdim : ringKrullDim (X.presheaf.stalk x) = (1 : WithBot ℕ∞)) :
    (⟨x, hx⟩ : {z : X // z ∉ U}) ∈ genericPoints {z : X // z ∉ U} := by
  have hclosed : IsClosed {z : X | z ∉ U} := U.isOpen.isClosed_compl
  have : QuasiSober {z : X // z ∉ U} :=
    hclosed.isClosedEmbedding_subtypeVal.quasiSober
  rw [AlgebraicGeometry.mem_genericPoints_iff_forall_specializes_eq]
  intro y hyx
  apply Subtype.ext
  by_contra hne
  exact y.property (mem_dense_open_of_specializes_of_stalk_dimension_one U hU x hdim
    y.val ((subtype_specializes_iff y ⟨x, hx⟩).mp hyx) hne)

/-- At every codimension-one point outside a dense open, the inverse image
of that open in the actual stalk spectrum is exactly the puncture. -/
theorem fromSpecStalk_preimage_dense_open_eq_puncturedSpectrumOpen
    {X : Scheme.{u}} [IsLocallyNoetherian X] (U : X.Opens)
    (hU : Dense (U : Set X)) (x : X) (hx : x ∉ U)
    (hdim : ringKrullDim (X.presheaf.stalk x) = (1 : WithBot ℕ∞)) :
    X.fromSpecStalk x ⁻¹ᵁ U = puncturedSpectrumOpen (X.presheaf.stalk x) :=
  fromSpecStalk_preimage_open_eq_puncturedSpectrumOpen U
    ⟨⟨x, hx⟩, mem_genericPoints_complement_of_stalk_dimension_one U hU x hx hdim⟩

end AlgebraicGeometry.Scheme
