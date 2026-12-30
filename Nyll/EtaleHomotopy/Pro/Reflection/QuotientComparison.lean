/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reflection.QuotientSystem
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Comparison of completion with the inverse system of quotients

The projection to the quotient by the kernel of any finite target
map refines that map. Thus the unit of the reflection on a constant
group is the canonical family of projections to its finite quotients.
-/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups ProCGroups.FiniteGroupClass

universe w t u

namespace EtaleHomotopy.Pro.FiniteTargets

variable (C : FiniteGroupClass.{u}) (S : GrpCat.{u})

/-- Any homomorphism to a finite target factors through the quotient by its kernel. -/
theorem exists_quotient (h : C.SubgroupClosed)
    (A : Reflection.Index (inclusion C) ((const.{w, t} _).obj S)) :
    ∃ N, Nonempty ((quotientIndex C S).obj N ⟶ A) := by
  obtain ⟨i, f, e⟩ := ((const.{w, t} _).obj S).exists_stage
    (T := (inclusion C).obj A.obj) A.val
  let g : S →* A.obj.obj := f.hom
  let N : Kernel C S := ⟨g.ker, inferInstance,
    C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivRange g).symm (h g.range A.obj.property)⟩
  let p : N.target ⟶ A.obj := ObjectProperty.homMk
    (GrpCat.ofHom (QuotientGroup.lift g.ker g le_rfl))
  exact ⟨N, ⟨⟨p, e⟩⟩⟩

/-- The small preorder of kernels with finite quotient in the variety is cofiltered. -/
theorem cofiltered_kernel (h : C.Variety) : IsCofiltered (Kernel C S) := by
  have := cofiltered C h
  exact IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (quotientIndex.{u, u} C S) (exists_quotient C S h.subgroupClosed)

/-- Finite quotient maps form an initial family among all maps to targets in the variety. -/
theorem initial_quotientIndex (h : C.Variety) : (quotientIndex.{w, t} C S).Initial := by
  have := cofiltered C h
  exact Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _
    (exists_quotient C S h.subgroupClosed)

variable (L : Set ℕ)

instance : IsCofiltered (Kernel (sigmaGroup L) S) :=
  cofiltered_kernel _ S (sigmaGroup_variety L)

instance : (quotientIndex.{w, t} (sigmaGroup L) S).Initial :=
  initial_quotientIndex _ S (sigmaGroup_variety L)

/-- The small pro-group of all finite `L`-quotients. -/
def finiteQuotients : Pro.{u, u} (LGroups.{u} L) := Pro.of (quotients (sigmaGroup L) S)

attribute [local instance] uliftCategory

/-- Put the small quotient system in the universe of the completion functor. -/
abbrev largeIndex :
    ULift.{max w (u + 1)} (Kernel (sigmaGroup L) S) ⥤ Kernel (sigmaGroup L) S :=
  ULift.equivalence.inverse

local instance : (largeIndex.{w} S L).IsEquivalence := by
  unfold largeIndex
  infer_instance

local instance : IsCofiltered (ULift.{max w (u + 1)} (Kernel (sigmaGroup L) S)) :=
  IsCofiltered.of_equivalence ULift.equivalence

/-- On constant groups the completion is the usual system of finite `L`-quotients. -/
def quotientIso :
    (completion.{w, u} L).obj ((const _).obj S) ≅
      (finiteQuotients S L).reindex (largeIndex S L) :=
  @reindexIso _ _ (Reflection.obj (inclusion (sigmaGroup L))
    ((const.{max w (u + 1), u} _).obj S)) _ _ _
    (largeIndex S L ⋙ quotientIndex (sigmaGroup L) S)
    (Functor.initial_comp (largeIndex.{w} S L)
      (quotientIndex.{max w (u + 1), u} (sigmaGroup L) S))

/-- Under the comparison, the unit gives the original quotient homomorphism. -/
theorem unit_quotient (N : Kernel (sigmaGroup L) S) :
    constToEquiv S ((inclusion (sigmaGroup L)).obj N.target)
      (((adjunction.{w, u} L).unit.app ((const _).obj S) ≫
          (Pro.map (inclusion (sigmaGroup L))).map (quotientIso S L).hom).app
          (ULift.up N)) = N.projection := by
  change constToEquiv S _ (((Reflection.adjunction (inclusion (sigmaGroup L))).unit.app _ ≫
    (Pro.map (inclusion (sigmaGroup L))).map (quotientIso.{w} S L).hom).app (ULift.up N)) = _
  rw [Reflection.adjunction_unit]
  change N.projection ≫ (inclusion (sigmaGroup L)).map (𝟙 N.target) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end EtaleHomotopy.Pro.FiniteTargets
