/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The open term under a change of coordinates

The comparison on the closed term gives a morphism of short exact
sequences by a kernel lift. The transformed kernel has zero restriction
to the closed part. Its own extension-by-zero counit is therefore an
isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleCohomology.Duality

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ C}

/-- The map on the kernel induced by the square on the closed part. -/
theorem exists_transport_kernel [F.Additive] {S : ShortComplex C} (hs : S.ShortExact)
    (u : F.obj S.X₂ ⟶ S.X₂) (v : F.obj S.X₃ ⟶ S.X₃) (h : F.map S.g ≫ v = u ≫ S.g) :
    ∃ w : F.obj S.X₁ ⟶ S.X₁, F.map S.f ≫ u = w ≫ S.f := by
  have := hs.mono_f
  have hz : (F.map S.f ≫ u) ≫ S.g = 0 := by
    rw [Category.assoc, ← h, ← Category.assoc, ← F.map_comp, S.zero, F.map_zero, zero_comp]
  obtain ⟨w, hw⟩ := hs.exact.lift' _ hz
  exact ⟨w, hw.symm⟩

/-- If the pullback square on the closed part commutes, a transformed
extension by zero is still supported on the open. -/
theorem isIso_of_transformed_support {I : C ⥤ D} {J : D ⥤ C} (i : I ⊣ J)
    [I.Additive] [J.Additive] [I.PreservesMonomorphisms] [F.PreservesMonomorphisms]
    {H : D ⥤ D} [H.Additive] (σ : I ⋙ H ≅ F ⋙ I)
    {X Y : C} (f : X ⟶ Y) [Mono f] (hf : f ≫ i.unit.app Y = 0)
    {A : C} {e : A ⟶ F.obj X} {w : e ≫ i.unit.app (F.obj X) = 0}
    (hs : (ShortComplex.mk e _ w).ShortExact) : IsIso e := by
  have hz : I.map f = 0 := by
    have he := congrArg (fun a => I.map a ≫ i.counit.app (I.obj Y)) hf
    rw [I.map_comp, Category.assoc, i.left_triangle_components, Category.comp_id,
      I.map_zero, zero_comp] at he
    exact he
  have hF : I.map (F.map f) = 0 := by
    apply (cancel_epi (σ.hom.app X)).mp
    have he := σ.hom.naturality f
    simp only [Functor.comp_map, hz, H.map_zero, zero_comp] at he
    rw [comp_zero]
    exact he.symm
  have h₁ : 𝟙 (I.obj (F.obj X)) = 0 := by
    apply (cancel_mono (I.map (F.map f))).mp
    rw [zero_comp, Category.id_comp, hF]
  have hu : i.unit.app (F.obj X) = 0 := by
    have he := congrArg (fun a => i.unit.app (F.obj X) ≫ J.map a) h₁
    simp only [Functor.comp_obj, Functor.id_obj, J.map_id, Category.comp_id, J.map_zero,
      comp_zero] at he
    exact he
  have : Mono e := hs.mono_f
  have : Epi e := hs.exact.epi_f_iff.mpr hu
  exact isIso_of_mono_of_epi e

end EtaleCohomology.Duality
