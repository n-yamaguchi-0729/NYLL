/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.BoundaryDetection
public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# The boundary test for inverse image on Ext

Under the adjunction between extension by zero and restriction, mapping
an extension to the open amounts to precomposing by the counit. Thus
the boundary test applies to the actual restriction on cohomology.
-/

public section

universe a b

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction

namespace EtaleCohomology.Duality

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D]
    {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Restriction followed by the Ext adjunction is precomposition by
the adjunction counit in every degree. -/
theorem extMap_mapExactFunctor {A B : C} {m : ℕ} (x : Ext.{a} A B m) :
    extMap adj (R.obj A) B m (x.mapExactFunctor R) =
      (Ext.mk₀ (adj.counit.app A)).comp x (zero_add m) := by
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp x adj.counit
  rw [Ext.comp_mapExactFunctor, Ext.id_mapExactFunctor] at h
  rw [extMap_apply]
  exact h

/-- The image under inverse image on Ext is detected by the boundary
pairing. Here the short exact sequence starts with the adjunction counit. -/
theorem exists_restriction_iff_boundary_zero [EnoughInjectives C]
    {A B O Z : C} {g : A ⟶ Z} {w : adj.counit.app A ≫ g = 0}
    (hs : (ShortComplex.mk (adj.counit.app A) g w).ShortExact)
    {ℓ n N m s : ℕ} [Fact ℓ.Prime] {t : Ext.{a} O B N →+ ZMod (ℓ ^ n)}
    (hJ : Ext.IsDualityPerfect O B N t (L.obj (R.obj A)))
    (hX : Ext.IsDualityPerfect O B N t A)
    (hm : s + 1 + m = N) (h : ∀ x : Ext.{a} (L.obj (R.obj A)) B m, ℓ ^ n • x = 0)
    (v : Ext.{b} (R.obj A) (R.obj B) m) :
    (∃ x : Ext.{a} A B m, x.mapExactFunctor R = v) ↔
      ∀ z : Ext.{a} O Z s,
        (z.comp hs.extClass rfl).comp (extMap adj (R.obj A) B m v) hm = 0 := by
  rw [← exists_extension_iff_boundary_zero hs hJ hX hm h]
  exact exists_congr fun x => by
    rw [← (extMap_bijective adj (R.obj A) B m).injective.eq_iff, extMap_mapExactFunctor]

end EtaleCohomology.Duality
