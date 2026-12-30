/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Connected
public import Nyll.ModuliOfCurves.Covers.Colimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# The geometric fiber detects isomorphisms

A summand inclusion that is bijective on the fiber has complementary
summand with empty fiber. Over a connected base this makes the summand
inclusion an isomorphism. Applying this argument first to a diagonal
then to the given map removes the monomorphism hypothesis.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w t

private theorem empty_summand {A B C : FintypeCat.{t}} (i : A ⟶ C) (j : B ⟶ C) [IsIso i]
    (h : IsColimit (BinaryCofan.mk i j)) : IsEmpty B := by
  let U := FintypeCat.incl
  let c := BinaryCofan.mk (U.map i) (U.map j)
  have hc : IsColimit c := mapIsColimitOfPreservesOfIsColimit U i j h
  have hd := ((Types.binaryCofan_isColimit_iff c).mp ⟨hc⟩).2.2.disjoint
  constructor
  intro b
  obtain ⟨a, ha⟩ := (asIso (U.map i)).toEquiv.surjective (U.map j b)
  exact Set.disjoint_left.mp hd (show U.map j b ∈ Set.range c.inl from ⟨a, ha⟩)
    ⟨b, rfl⟩

private theorem reflects_of_empty {C : Type w} [Category.{v} C] [PreGaloisCategory C]
    (F : C ⥤ FintypeCat.{u}) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ A, IsEmpty (F.obj A) → IsInitial A) : F.ReflectsIsomorphisms := by
  have hm {A B : C} (i : A ⟶ B) [Mono i] [IsIso (F.map i)] : IsIso i := by
    obtain ⟨Z, j, ⟨hs⟩⟩ := PreGaloisCategory.monoInducesIsoOnDirectSummand i
    have he := empty_summand (F.map i) (F.map j)
      (mapIsColimitOfPreservesOfIsColimit F i j hs)
    exact (BinaryCofan.isColimit_iff_isIso_inl (h Z he) (BinaryCofan.mk i j)).mp ⟨hs⟩
  constructor
  intro A B f hf
  have : IsIso (pullback.fst (F.map f) (F.map f)) := isIso_fst_of_mono (F.map f)
  have : IsIso (F.map (pullback.fst f f)) := by
    rw [← PreservesPullback.iso_hom_fst]
    exact IsIso.comp_isIso
  have : IsIso (F.map (pullback.diagonal f)) := by
    apply IsIso.of_isIso_fac_right (f := F.map (pullback.fst f f)) (h := 𝟙 (F.obj A))
    rw [← F.map_comp, pullback.diagonal_fst, F.map_id]
  have : Mono f := (pullback.isIso_diagonal_iff f).mp (hm (pullback.diagonal f))
  exact hm f

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u})
  (d : D) {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ r.obj d) [IsSepClosed Ω]

instance : PreservesFiniteColimits (fiber r d ξ) :=
  comp_preservesFiniteColimits (evaluation r d) (FiniteEtale.fiber ξ)

section

variable [PreGaloisCategory (Cover r)] [TestConnected r]

theorem fiber_reflects [PreservesFiniteLimits (fiber r d ξ)] :
    (fiber r d ξ).ReflectsIsomorphisms :=
  reflects_of_empty (fiber r d ξ) fun X h => initialOfEmpty X (empty_of_fiber X d ξ h)

end

end Nyll.ModuliOfCurves.Cover
