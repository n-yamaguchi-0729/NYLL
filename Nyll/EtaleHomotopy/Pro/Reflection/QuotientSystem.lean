/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reflection.FiniteGroups
public import Nyll.EtaleHomotopy.Pro.Constant
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The small inverse system of finite quotients of a discrete group

The index is the preorder of normal subgroups with quotient in the
chosen class. The quotient maps give a fully faithful functor into
the category of all maps from the constant pro-group to finite targets.
-/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups

universe w t u

namespace EtaleHomotopy.Pro.FiniteTargets

variable (C : FiniteGroupClass.{u}) (S : GrpCat.{u})

/-- A normal subgroup defining a quotient in the given class. -/
structure Kernel where
  /-- The kernel of the projection. -/
  subgroup : Subgroup S
  /-- The kernel is normal. -/
  normal : subgroup.Normal
  /-- The quotient belongs to the given finite class. -/
  mem : C (S ⧸ subgroup)

attribute [instance] Kernel.normal

instance : Preorder (Kernel C S) := Preorder.lift Kernel.subgroup

variable {C S}

/-- The group attached to a kernel. -/
abbrev Kernel.target (N : Kernel C S) :=
  ofGroup C (S ⧸ N.subgroup) N.mem

/-- The projection to this quotient. -/
def Kernel.projection (N : Kernel C S) : S ⟶ (inclusion C).obj N.target :=
  GrpCat.ofHom (QuotientGroup.mk' N.subgroup)

theorem Kernel.surjective (N : Kernel C S) : Function.Surjective N.projection :=
  QuotientGroup.mk'_surjective _

/-- Morphisms to any target are determined by their composite with the projection. -/
theorem Kernel.hom_ext (N : Kernel C S) {T : (property C).FullSubcategory}
    {f g : N.target ⟶ T}
    (h : N.projection ≫ (inclusion C).map f = N.projection ≫ (inclusion C).map g) :
    f = g := by
  apply (inclusion C).map_injective
  refine GrpCat.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := N.surjective x
  exact ConcreteCategory.congr_hom h y

/-- The canonical projection between two quotients. -/
def transition {N M : Kernel C S} (a : N ⟶ M) : N.target ⟶ M.target :=
  ObjectProperty.homMk (GrpCat.ofHom (QuotientGroup.map N.subgroup M.subgroup
    (MonoidHom.id S) a.le))

theorem projection_transition {N M : Kernel C S} (a : N ⟶ M) :
    N.projection ≫ (inclusion C).map (transition a) = M.projection := rfl

theorem transition_surjective {N M : Kernel C S} (a : N ⟶ M) :
    Function.Surjective ((inclusion C).map (transition a)) := by
  intro x
  obtain ⟨y, rfl⟩ := M.surjective x
  exact ⟨N.projection y, rfl⟩

variable (C S)

/-- The inverse system of finite quotients. -/
def quotients : Kernel C S ⥤ (property C).FullSubcategory where
  obj N := N.target
  map a := transition a
  map_id N := N.hom_ext rfl
  map_comp {N _ _} _ _ := N.hom_ext rfl

/-- Each quotient defines a stage of the completion of the constant system. -/
def quotientIndex : Kernel C S ⥤ Reflection.Index (inclusion C) ((const.{w, t} _).obj S) where
  obj N := Reflection.fromStage _ _ ConstIndex.mk N.projection
  map a := ⟨transition a, rfl⟩
  map_id N := Functor.Elements.Hom.ext ((quotients C S).map_id N)
  map_comp a b := Functor.Elements.Hom.ext ((quotients C S).map_comp a b)

instance : (quotientIndex.{w, t} C S).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : (quotientIndex.{w, t} C S).Full where
  map_surjective {N M} f := by
    have h : N.projection ≫ (inclusion C).map f.hom = M.projection :=
      congrArg (constToEquiv S ((inclusion C).obj M.target)) f.map_val
    have le : N ≤ M := by
      intro x hx
      apply (QuotientGroup.eq_one_iff x).mp
      have hn : N.projection x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      change M.projection x = 1
      rw [← h]
      exact (congrArg ((inclusion C).map f.hom) hn).trans (map_one _)
    exact ⟨homOfLE le, Functor.Elements.Hom.ext (N.hom_ext h.symm)⟩

end EtaleHomotopy.Pro.FiniteTargets
