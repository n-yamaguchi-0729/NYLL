/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.ValuedPoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.SchemeTheory.Morphisms.UnramifiedHomExt
public import Nyll.SchemeTheory.FiniteEtale.Geometry
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Detecting relative morphisms on rational points

The relative equalizer is open because the target is unramified. A closed
point in the complement would be rational. No reducedness assumption is
needed on the source.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale (fiber fiberObjEquivHom fiberObjEquivHom_naturality)

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- An open immersion hitting every rational point of a locally finite type
target over an algebraically closed field is an isomorphism. -/
theorem isIso_of_rational_lifts {Y : Scheme.{u}} (r : X ⟶ Spec (.of k))
    [LocallyOfFiniteType r] (j : Y ⟶ X) [IsOpenImmersion j]
    (h : ∀ x : Point r, ∃ y : Spec (.of k) ⟶ Y, y ≫ j = x.val) : IsIso j := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  refine (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance, ⟨fun t => ?_⟩⟩
  by_contra ht
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (Z := (Set.range j)ᶜ) ⟨t, ht⟩ j.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
  obtain ⟨l, hl⟩ := h ⟨pointOfClosedPoint r z hzc, pointOfClosedPoint_comp r z hzc⟩
  apply hz
  refine ⟨l (IsLocalRing.closedPoint k), ?_⟩
  change (l ≫ j) (IsLocalRing.closedPoint k) = z
  rw [hl]
  exact pointOfClosedPoint_apply r z hzc _

/-- Relative maps with unramified target are determined on the rational
points of the source whenever it is locally of finite type over k. -/
theorem hom_ext_of_rational {U V : Over X} (r : U.left ⟶ Spec (.of k))
    [LocallyOfFiniteType r] [FormallyUnramified V.hom] [LocallyOfFiniteType V.hom]
    (a b : U ⟶ V) (h : ∀ x : Point r, x.val ≫ a.left = x.val ≫ b.left) : a = b := by
  let j := (equalizer.ι a b).left
  have : IsOpenImmersion j := isOpenImmersion_equalizer_ι_left_of_unramified a b
  have : IsIso j := by
    apply isIso_of_rational_lifts r j
    intro x
    let A := Over.mk (x.val ≫ U.hom)
    let i : A ⟶ U := Over.homMk x.val rfl
    have hi : i ≫ a = i ≫ b := CategoryTheory.Over.OverMorphism.ext (h x)
    exact ⟨(equalizer.lift i hi).left,
      congrArg (fun m : A ⟶ U => m.left) (equalizer.lift_ι i hi)⟩
  apply CategoryTheory.Over.OverMorphism.ext
  apply (cancel_epi j).mp
  exact congrArg (fun m : equalizer a b ⟶ V => m.left) (equalizer.condition a b)

/-- Equality on all geometric fibers above rational points detects
morphisms of covers even on disconnected and nonreduced schemes. -/
theorem finiteEtale_hom_ext (r : X ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    {U V : FiniteEtale X} (a b : U ⟶ V)
    (h : ∀ x : Point r, (fiber x.val).map a = (fiber x.val).map b) : a = b := by
  have : FormallyUnramified V.toComma.hom := inferInstanceAs (FormallyUnramified V.hom)
  have : LocallyOfFiniteType V.toComma.hom := inferInstanceAs (LocallyOfFiniteType V.hom)
  apply (FiniteEtale.forget X).map_injective
  change a.hom = b.hom
  apply hom_ext_of_rational (U.hom ≫ r)
  intro v
  let x : Point r := ⟨v.val ≫ U.hom, (Category.assoc _ _ _).trans v.over⟩
  let j : Over.mk x.val ⟶ U.toComma := Over.homMk v.val rfl
  obtain ⟨y, hy⟩ := (fiberObjEquivHom x.val U).surjective j
  have he : j ≫ a.hom = j ≫ b.hom := by
    rw [← hy, fiberObjEquivHom_naturality, fiberObjEquivHom_naturality, h]
  exact congrArg (fun i : Over.mk x.val ⟶ V.toComma => i.left) he

/-- A morphism of covers that is invertible in every rational fiber is
invertible in the finite étale category. -/
theorem isIso_of_rational_fibers (r : X ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    {U V : FiniteEtale X} (a : U ⟶ V)
    (h : ∀ x : Point r, IsIso ((fiber x.val).map a)) : IsIso a := by
  have ha : Mono a := by
    constructor
    intro W b c e
    apply finiteEtale_hom_ext r b c
    intro x
    have := h x
    apply (cancel_mono ((fiber x.val).map a)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, e]
  have : IsOpenImmersion a.left := ((FiniteEtale.mono_iff X U V a).mp ha).1
  suffices IsIso a.left from FiniteEtale.isIso_of_isIso_left a
  apply isIso_of_rational_lifts (V.hom ≫ r) a.left
  intro v
  let x : Point r := ⟨v.val ≫ V.hom, (Category.assoc _ _ _).trans v.over⟩
  let j : Over.mk x.val ⟶ V.toComma := Over.homMk v.val rfl
  obtain ⟨y, hy⟩ := (fiberObjEquivHom x.val V).surjective j
  have := h x
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso ((fiber x.val).map a)).2 y
  refine ⟨(fiberObjEquivHom x.val U w).left, ?_⟩
  have he : fiberObjEquivHom x.val U w ≫ a.hom = j := by
    rw [fiberObjEquivHom_naturality, hw, hy]
  exact congrArg (fun i : Over.mk x.val ⟶ V.toComma => i.left) he

end Nyll.ModuliOfCurves.Comparison
