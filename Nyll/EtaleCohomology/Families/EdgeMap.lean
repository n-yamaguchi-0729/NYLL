/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import Nyll.EtaleCohomology.Families.EdgeAdjunction
public import Nyll.EtaleCohomology.Families.EdgeExtension

/-!
# The edge map to global sections of a higher direct image

The source is an effaceable δ-functor. Global sections of the higher
direct images form a δ-family, which is enough to extend the degree-zero
adjunction. This gives the map on the original Ext cohomology groups and
its compatibility with all coefficient morphisms and boundaries.
-/

public noncomputable section

universe u v w c d

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

section

open Stacks.DerivedIndexing

variable {C : Type c} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
    {D : Type d} [Category.{w} D] [Abelian D]
    (U : C) (V : D) (R : C ⥤ D) [R.Additive]

-- Identify the components of the δ-functor with Rⁿ before specializing
-- to étale sheaves. The three laws then refer to the very same map.
private structure DerivedEdge where
  adj : ∀ K, Ext.{w} U K 0 ≃+ (V ⟶ (R.rightDerived 0).obj K)
  map : ∀ (n : ℕ) (K : C), Ext.{w} U K n →+ (V ⟶ (R.rightDerived n).obj K)
  zero : ∀ (K : C) (x : Ext.{w} U K 0), map 0 K x = adj K x
  naturality : ∀ (n : ℕ) {K M : C} (f : K ⟶ M) (x : Ext.{w} U K n),
    map n M (x.comp (Ext.mk₀ f) (add_zero n)) = map n K x ≫ (R.rightDerived n).map f
  boundary : ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) (x : Ext.{w} U S.X₃ n),
    map (n + 1) S.X₁ (x.comp hS.extClass rfl) =
      map n S.X₃ x ≫ (rightDerivedDeltaFunctorOfEnoughInjectives R).δ hS n

private def extendDerivedEdge
    (a : ∀ K, Ext.{w} U K 0 ≃+ (V ⟶ (R.rightDerived 0).obj K))
    (ha : ∀ {K M : C} (f : K ⟶ M) (x : Ext.{w} U K 0),
      a M (x.comp (Ext.mk₀ f) rfl) = a K x ≫ (R.rightDerived 0).map f) :
    DerivedEdge U V R :=
  let T := rightDerivedDeltaFunctorOfEnoughInjectives R
  let b := fun K => (a K).toAddMonoidHom
  { adj := a
    map := edgeExtension U V T b ha
    zero := edgeExtension_zero U V T b ha
    naturality := edgeExtension_naturality U V T b ha
    boundary := edgeExtension_boundary U V T b ha }

end

private def directImageEdge :=
  extendDerivedEdge (sectionSource X) (sectionSource Y) (smallEtalePushforwardAb g)
    (edgeZeroEquiv g) (edgeZeroEquiv_naturality g)

/-- The edge map sends an étale cohomology class on the total space
to its section of the corresponding higher direct image. -/
def edgeMap := (directImageEdge g).map

/-- The edge map in degree zero recovers the original adjunction. -/
theorem edgeMap_zero (K : Sheaf (smallEtaleTopology X) Ab.{u + 1}) (x : Sheaf.H.{u + 1} K 0) :
    edgeMap g 0 K x = edgeZeroEquiv g K x :=
  (directImageEdge g).zero K x

/-- The edge map is natural in the coefficient sheaf. -/
theorem edgeMap_naturality (n : ℕ) {K M : Sheaf (smallEtaleTopology X) Ab.{u + 1}} (a : K ⟶ M)
    (x : Sheaf.H.{u + 1} K n) :
    edgeMap g n M (x.comp (Ext.mk₀ a) (add_zero n)) =
      edgeMap g n K x ≫ ((smallEtalePushforwardAb g).rightDerived n).map a :=
  (directImageEdge g).naturality n a x

/-- The edge map intertwines the two connecting maps. -/
theorem edgeMap_boundary {S : ShortComplex (Sheaf (smallEtaleTopology X) Ab.{u + 1})}
    (hS : S.ShortExact) (n : ℕ) (x : Sheaf.H.{u + 1} S.X₃ n) :
    edgeMap g (n + 1) S.X₁ (x.comp hS.extClass rfl) =
      edgeMap g n S.X₃ x ≫ directImageδ g hS n :=
  (directImageEdge g).boundary hS n x

end EtaleCohomology.Families
