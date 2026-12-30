/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.BoundaryAdjunction

/-!
# The obstruction pairing in open and closed coordinates

The two exact adjunctions express both inputs by self-extensions on
the corresponding part. The output lives on the ambient space.
-/

@[expose] public noncomputable section

universe a b c

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction

namespace EtaleCohomology.Duality

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} E]
    [EnoughInjectives E]
    {L : D ⥤ C} {R : C ⥤ D} {I : C ⥤ E} {J : E ⥤ C}
    (j : L ⊣ R) (i : I ⊣ J)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    {O : C} {w : j.counit.app O ≫ i.unit.app O = 0}
    (hs : (ShortComplex.mk (j.counit.app O) (i.unit.app O) w).ShortExact)
    {m s N : ℕ} (hm : s + 1 + m = N)

/-- The connecting image of a closed class, composed with the open
class via the extension-by-zero adjunction. -/
def boundaryForm :
    Ext.{b} (R.obj O) (R.obj O) m →+ Ext.{c} (I.obj O) (I.obj O) s →+ Ext.{a} O O N :=
  let e := AddEquiv.ofBijective _ (extMap_bijective i O (I.obj O) s)
  let δ := (hs.extClass.postcomp O (show s + 1 = s + 1 by rfl)).comp
    e.symm.toAddMonoidHom
  AddMonoidHom.mk'
    (fun y => ((extMap j (R.obj O) O m y).postcomp O hm).comp δ)
    (by
      intro y z
      ext x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
        map_add])

/-- Evaluation using a representative of the closed class before
the adjunction, convenient for naturality. -/
theorem boundaryForm_extMap (y : Ext.{b} (R.obj O) (R.obj O) m)
    (x : Ext.{a} O (J.obj (I.obj O)) s) :
    boundaryForm j i hs hm y (extMap i O (I.obj O) s x) =
      (x.comp hs.extClass rfl).comp (extMap j (R.obj O) O m y) hm := by
  let e := AddEquiv.ofBijective _ (extMap_bijective i O (I.obj O) s)
  change ((e.symm (e x)).comp hs.extClass rfl).comp (extMap j (R.obj O) O m y) hm = _
  rw [e.symm_apply_apply]

variable [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The left kernel of the boundary form is the image of restriction. -/
theorem exists_restriction_iff_boundaryForm_zero [EnoughInjectives C]
    {ℓ n : ℕ} [Fact ℓ.Prime] {t : Ext.{a} O O N →+ ZMod (ℓ ^ n)}
    (hJ : Ext.IsDualityPerfect O O N t (L.obj (R.obj O)))
    (hX : Ext.IsDualityPerfect O O N t O)
    (h : ∀ x : Ext.{a} (L.obj (R.obj O)) O m, ℓ ^ n • x = 0)
    (v : Ext.{b} (R.obj O) (R.obj O) m) :
    (∃ x : Ext.{a} O O m, x.mapExactFunctor R = v) ↔
      ∀ z, boundaryForm j i hs hm v z = 0 := by
  rw [exists_restriction_iff_boundary_zero j hs hJ hX hm h]
  constructor
  · intro hv z
    obtain ⟨x, rfl⟩ := (extMap_bijective i O (I.obj O) s).surjective z
    rw [boundaryForm_extMap]
    exact hv x
  · intro hv x
    rw [← boundaryForm_extMap]
    exact hv _

end EtaleCohomology.Duality
