/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.PointedSpaces

/-!
# Forgetting the empty set of labels

The projection with no labels has a canonical inverse, over the original
site. This includes all automorphisms of the unmarked family.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.PresheafOfCategories (elements_hom_ext elementsIsoOfBaseIso)

universe u v w u' v' t

namespace Markings

variable {D : Type w} [Category.{v} D] {C : Type u'} [Category.{v'} C]
  (M : Dᵒᵖ ⥤ Type t) (h : ∀ d, Unique (M.obj d))

/-- Supply the unique marking, compatibly with all arrows. -/
def addUnique : D ⥤ El M where
  obj d := ⟨d, Discrete.mk (h (op d)).default⟩
  map {d e} f := ⟨f, Discrete.eqToHom ((h (op d)).uniq (M.map f.op (h (op e)).default)).symm⟩
  map_id _ := elements_hom_ext _ _ rfl
  map_comp _ _ := elements_hom_ext _ _ rfl

/-- Forgetting a unique marking gives an equivalence over any base category. -/
def uniqueEquivalence (p : D ⥤ C) :
    StacksRepresentableCFG.EquivalenceOver (forget M ⋙ p) p where
  hom := ⟨forget M, rfl⟩
  inv := ⟨addUnique M h, rfl⟩
  unitIso := NatIso.ofComponents (fun X =>
    elementsIsoOfBaseIso (Iso.refl X.base) (by
      let : Unique (M.obj (op X.base)) := h (op X.base)
      exact Subsingleton.elim _ _)) (by
        intro X Y f
        apply elements_hom_ext
        exact (Category.comp_id f.base).trans (Category.id_comp f.base).symm)
  counitIso := Iso.refl _
  unit_over := by
    apply NatTrans.ext
    funext X
    exact p.map_id X.base
  counit_over := by
    apply NatTrans.ext
    funext X
    exact p.map_id X

end Markings

namespace Spaces.Family

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}
  (F : Family r) (ι : Type) [IsEmpty ι]

/-- The unique empty tuple lies over the identity of the base scheme. -/
def emptyMarking (d : D) : (F.configurations ι).Section d := by
  let t : Tuple (F.proj.app d) ι (op (r.obj d)) :=
    ⟨𝟙 _, isEmptyElim, fun i => isEmptyElim i⟩
  exact ⟨⟨t, (mem_configuration _ t).mpr fun i => isEmptyElim i⟩, rfl⟩

/-- No section or field point of the curve is required when there are no labels. -/
abbrev uniqueEmptyMarking (d : Dᵒᵖ) : Unique ((F.markings ι).obj d) where
  default := F.emptyMarking ι d.unop
  uniq s := by
    refine Subtype.ext (Subtype.ext (Tuple.ext ?_ ?_))
    · exact s.property
    · exact funext fun i => isEmptyElim i

/-- The equivalence with the unmarked category uses the actual forgetful map. -/
def emptyEquivalence (p : D ⥤ BigFppfOver B S hS) :
    StacksRepresentableCFG.EquivalenceOver (Markings.forget (F.markings ι) ⋙ p) p :=
  Markings.uniqueEquivalence (F.markings ι) (F.uniqueEmptyMarking ι) p

end Spaces.Family

end Nyll.ModuliOfCurves
