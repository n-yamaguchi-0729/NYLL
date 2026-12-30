/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtTransport
public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Endomorphisms of the coefficient unit and their action on extensions

Scalar endomorphisms of the unit extend to natural endomorphisms of
the identity functor. Consequently the transport of a self-extension
does not depend on the choice of the coefficient isomorphism. No
connectedness of the underlying space is required.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace EtaleCohomology.Classical

variable {C : Type*} [Category* C] [Abelian C] [HasExt C] [MonoidalCategory C]
    {O : C} {m : ℕ}

omit [Abelian C] [HasExt C] in
private theorem scalar_extension (e : 𝟙_ C ≅ O) (f : O ⟶ O) :
    ∃ η : 𝟭 C ⟶ 𝟭 C, η.app O = f := by
  let g := e.hom ≫ f ≫ e.inv
  let η : 𝟭 C ⟶ 𝟭 C :=
    (leftUnitorNatIso C).inv ≫ (tensoringLeft C).map g ≫ (leftUnitorNatIso C).hom
  have h : η.app (𝟙_ C) = g := by
    change (λ_ (𝟙_ C)).inv ≫ g ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = g
    rw [unitors_inv_equal, unitors_equal, whiskerRight_id, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  refine ⟨η, (cancel_epi e.hom).mp ?_⟩
  have he : e.hom ≫ η.app O = η.app (𝟙_ C) ≫ e.hom := η.naturality e.hom
  rw [he, h]
  dsimp only [g]
  rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- All self-extensions of a tensor unit commute with all its degree-zero
endomorphisms. -/
theorem selfExt_central (e : 𝟙_ C ≅ O) (f : O ⟶ O) (x : Ext O O m) :
    x.comp (Ext.mk₀ f) (add_zero m) = (Ext.mk₀ f).comp x (zero_add m) := by
  obtain ⟨η, rfl⟩ := scalar_extension e f
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp x η
  rw [Ext.id_mapExactFunctor] at h
  exact h

/-- Transport with one invertible coefficient map implies transport
with any other coefficient map. -/
theorem TransportsExt.of_unit {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {u : F.obj O ⟶ O} [IsIso u] {x y : Ext O O m}
    (h : TransportsExt F u u x y) (e : 𝟙_ C ≅ O) (v : F.obj O ⟶ O) :
    TransportsExt F v v x y := by
  have he (f : O ⟶ O) : TransportsExt F (u ≫ f) (u ≫ f) x y := by
    unfold TransportsExt at h ⊢
    rw [← Ext.mk₀_comp_mk₀ u f, ← Ext.comp_assoc_of_third_deg_zero, h,
      Ext.comp_assoc_of_third_deg_zero, selfExt_central e, Ext.mk₀_comp_mk₀_assoc,
      Ext.mk₀_comp_mk₀]
  have hv := he (inv u ≫ v)
  rw [IsIso.hom_inv_id_assoc] at hv
  exact hv

end EtaleCohomology.Classical
