/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reflection.FullyFaithful
public import Nyll.ProCGroups.FiniteGroups.ProductClosure
public import Nyll.ProCGroups.FiniteGroups.StandardClasses

/-!
# Completion of pro-groups at a set of primes

First treat a variety of finite groups. Products give cones over pairs
of targets and equalizer subgroups equalize parallel morphisms. For a
set of primes this gives the pro-group completion preceding Friedlander's
theorem on completion of pointed homotopy types.
-/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups ProCGroups.FiniteGroupClass

universe w u

namespace EtaleHomotopy.Pro.FiniteTargets

variable (C : FiniteGroupClass.{u})

/-- The class viewed inside the category of all discrete groups. -/
def property : ObjectProperty GrpCat.{u} := fun G ↦ C G

/-- The full inclusion of groups belonging to the specified class. -/
abbrev inclusion := (property C).ι

/-- Bundle a member of the class as a finite target. -/
abbrev ofGroup (G : Type u) [Group G] (h : C G) : (property C).FullSubcategory :=
  ⟨GrpCat.of G, h⟩

/-- A variety of finite groups has cofiltered categories of targets. -/
theorem cofiltered (h : C.Variety) (S : GrpCat.{u}) :
    IsCofiltered (StructuredArrow S (inclusion C)) where
  nonempty := by
    let T := ofGroup C PUnit (variety_one_mem_of_isomClosed h C.isomClosed)
    exact ⟨StructuredArrow.mk (Y := T) (GrpCat.ofHom (1 : S →* PUnit))⟩
  cone_objs A B := by
    let T := ofGroup C (A.right.obj × B.right.obj)
      (FiniteProductClosed.prod h.finiteProductClosed A.right.property B.right.property)
    let D : StructuredArrow S (inclusion C) :=
      StructuredArrow.mk (Y := T) (GrpCat.ofHom (A.hom.hom.prod B.hom.hom))
    exact ⟨D, StructuredArrow.homMk (ObjectProperty.homMk
        (GrpCat.ofHom (MonoidHom.fst _ _))) rfl,
      StructuredArrow.homMk (ObjectProperty.homMk
        (GrpCat.ofHom (MonoidHom.snd _ _))) rfl, trivial⟩
  cone_maps {A B} f g := by
    let H := ((inclusion C).map f.right).hom.eqLocus ((inclusion C).map g.right).hom
    let T := ofGroup C H (h.subgroupClosed H A.right.property)
    have hmem (s : S) : A.hom.hom s ∈ H :=
      ConcreteCategory.congr_hom ((StructuredArrow.w f).trans (StructuredArrow.w g).symm) s
    let D : StructuredArrow S (inclusion C) :=
      StructuredArrow.mk (Y := T) (GrpCat.ofHom (A.hom.hom.codRestrict H hmem))
    refine ⟨D, StructuredArrow.homMk (ObjectProperty.homMk (GrpCat.ofHom H.subtype)) rfl, ?_⟩
    apply StructuredArrow.hom_ext
    apply (inclusion C).map_injective
    exact GrpCat.ext fun x ↦ x.property

/-- Finite groups whose prime divisors belong to `L`. -/
abbrev LGroups (L : Set ℕ) := (property (sigmaGroup.{u} L)).FullSubcategory

instance (L : Set ℕ) (S : GrpCat.{u}) :
    IsCofiltered (StructuredArrow S (inclusion (sigmaGroup L))) :=
  cofiltered _ (sigmaGroup_variety L) S

/-- Completion of an arbitrary pro-group in finite `L`-groups. -/
def completion (L : Set ℕ) :
    Pro.{max w (u + 1), u} GrpCat.{u} ⥤ Pro.{max w (u + 1), u} (LGroups.{u} L) :=
  Reflection.completion (inclusion (sigmaGroup L))

/-- The pro-`L` completion functor is left adjoint to the inclusion. -/
def adjunction (L : Set ℕ) :
    completion.{w, u} L ⊣ Pro.map (inclusion (sigmaGroup L)) :=
  Reflection.adjunction _

end EtaleHomotopy.Pro.FiniteTargets
