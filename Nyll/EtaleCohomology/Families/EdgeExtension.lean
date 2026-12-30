/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.EffaceableFamily
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# Extending the degree-zero edge comparison

A natural degree-zero map from Hom to sections of the initial functor
of a δ-functor extends canonically to all Ext groups. Postcomposition
with Hom need not be exact.
-/

public noncomputable section

universe w v u u'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace EtaleCohomology.Families

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
    {D : Type u'} [Category.{w} D] [Abelian D]
    (U : C) (V : D) (T : DeltaFunctor C D)
    (a : ∀ K, Ext.{w} U K 0 →+ (V ⟶ (T.functor 0).obj K))
    (ha : ∀ {K M} (f : K ⟶ M) (x : Ext.{w} U K 0),
      a M (x.comp (Ext.mk₀ f) rfl) = a K x ≫ (T.functor 0).map f)

private abbrev sectionFamily :=
  DeltaFunctor.DeltaFamily.postcomp T (preadditiveCoyoneda.obj (op V))

private abbrev cohomology :=
  ModuleSheafCohomology.extDeltaFunctor.{w} (𝟭 _) U

private instance effaceable : (cohomology.{w} U).Effaceable := by
  apply DeltaFunctor.Effaceable.of_isZero_injective
  intro n I hI
  have := Ext.subsingleton_of_injective.{w} U I n
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Ext.{w} U I (n + 1)))

private def edgeZero (ha : ∀ {K M} (f : K ⟶ M) (x : Ext.{w} U K 0),
    a M (x.comp (Ext.mk₀ f) rfl) = a K x ≫ (T.functor 0).map f) :
    (cohomology U).functor 0 ⟶ (sectionFamily V T).functor 0 where
  app K := AddCommGrpCat.ofHom (a K)
  naturality _ _ f := by
    ext x
    exact ha f x

/-- Extension to all degrees. -/
def edgeExtension (ha : ∀ {K M} (f : K ⟶ M) (x : Ext.{w} U K 0),
    a M (x.comp (Ext.mk₀ f) rfl) = a K x ≫ (T.functor 0).map f)
    (n : ℕ) (K : C) : Ext.{w} U K n →+ (V ⟶ (T.functor n).obj K) :=
  (((sectionFamily V T).liftFamily (cohomology U) (edgeZero U V T a ha) n).app K).hom

/-- The extension has the prescribed degree-zero component. -/
theorem edgeExtension_zero (K : C) (x : Ext.{w} U K 0) :
    edgeExtension U V T a ha 0 K x = a K x := by
  rw [edgeExtension, DeltaFunctor.DeltaFamily.liftFamily_zero]
  rfl

/-- The extension is natural. -/
theorem edgeExtension_naturality (n : ℕ) {K M : C} (f : K ⟶ M) (x : Ext.{w} U K n) :
    edgeExtension U V T a ha n M (x.comp (Ext.mk₀ f) (add_zero n)) =
      edgeExtension U V T a ha n K x ≫ (T.functor n).map f :=
  ConcreteCategory.congr_hom
    (((sectionFamily V T).liftFamily (cohomology U) (edgeZero U V T a ha) n).naturality f) x

/-- The extension commutes with the connecting maps. -/
theorem edgeExtension_boundary {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (x : Ext.{w} U S.X₃ n) :
    edgeExtension U V T a ha (n + 1) S.X₁ (x.comp hS.extClass rfl) =
      edgeExtension U V T a ha n S.X₃ x ≫ T.δ hS n :=
  ConcreteCategory.congr_hom
    ((sectionFamily V T).δ_comp_liftFamily (edgeZero U V T a ha) hS n) x

end EtaleCohomology.Families
