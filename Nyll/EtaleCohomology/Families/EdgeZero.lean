/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.EdgeMap
public import Nyll.EtaleCohomology.Families.SectionSquare

/-!
# Base change of edge sections in degree zero

The comparison is the canonical base change map before any hypotheses
which imply its invertibility. The calculation in degree zero extends to
higher degrees by lifting to the preceding cohomology of a quotient.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

-- Compute the degree-zero transpose while the adjunction and its
-- comparison with the initial derived functor are still abstract.
private theorem edgeAdjunction_mk₀ {C : Type*} [Category* C] [Abelian C] [HasExt.{v} C]
    {D : Type*} [Category.{v} D] [Abelian D] {L : D ⥤ C} {R T : C ⥤ D} [L.Additive]
    (adj : L ⊣ R) {U : C} {V : D} (e : L.obj V ≅ U)
    (z : ∀ K, R.obj K ⟶ T.obj K) [∀ K, IsIso (z K)] {K : C} (x : U ⟶ K) :
    edgeAdjunction adj e z K (Ext.mk₀ x) = adj.homEquiv V K (e.hom ≫ x) ≫ z K := by
  change adj.homEquiv V K (e.hom ≫ Ext.addEquiv₀ (Ext.addEquiv₀.symm x)) ≫ z K = _
  rw [AddEquiv.apply_symm_apply]

private theorem paste_sections {C : Type*} [Category* C] {U A B D E : C}
    {s : U ⟶ A} {v : U ⟶ B} {t : U ⟶ D} {r : A ⟶ B} {q : A ⟶ D} {p : B ⟶ E} {w : D ⟶ E}
    (hv : v = s ≫ r) (ht : t = s ≫ q) (h : q ≫ w = r ≫ p) :
    v ≫ p = t ≫ w := by
  rw [hv, ht, Category.assoc, Category.assoc, h]

variable {X Y Z T : Scheme.{u}}

/-- Pulling back a section is natural in its coefficients. -/
theorem pullSection_comp (b : Z ⟶ Y)
    {F G : Sheaf (smallEtaleTopology Y) Ab.{u + 1}}
    (x : sectionSource Y ⟶ F) (a : F ⟶ G) :
    pullSection b (x ≫ a) = pullSection b x ≫ (smallEtalePullbackAb b).map a :=
  Stacks.DerivedFunctor.comp_map_comp (smallEtalePullbackAb b)
    ((smallEtalePullbackAbConstantIso b).inv.app (AddCommGrpCat.of (ULift.{u + 1} ℤ))) x a

/-- The edge section of a degree-zero class is adjunction followed by
the degree-zero unit. -/
theorem edgeMap_mk₀ (g : X ⟶ Y)
    {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}}
    (x : sectionSource X ⟶ K) :
    edgeMap g 0 K (Ext.mk₀ x) = pushSection g x ≫ zeroUnit g K :=
  (edgeMap_zero g K (Ext.mk₀ x)).trans
    (edgeAdjunction_mk₀ (U := sectionSource X) (V := sectionSource Y)
      (T := (smallEtalePushforwardAb g).rightDerived 0) (smallEtaleAdjunctionAb g)
      ((smallEtalePullbackAbConstantIso g).app (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
      (zeroUnit g) x)

private theorem pullback_mk₀ (e : T ⟶ X)
    {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}} (f : sectionSource X ⟶ K) :
    etaleCohomologyPullback e (𝟙 ((smallEtalePullbackAb e).obj K)) 0 (Ext.mk₀ f) =
      Ext.mk₀ (pullSection e f) := by
  simp only [etaleCohomologyPullback_mk₀, Category.comp_id, pullSection]

variable (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g)

private theorem pushSection_baseChange_zero
    {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}} (f : sectionSource X ⟶ K) :
    pushSection h (pullSection e f) ≫ zeroUnit h ((smallEtalePullbackAb e).obj K) =
      pullSection b (pushSection g f ≫ zeroUnit g K) ≫
        (higherBaseChangeMapAb b g h e w 0).app K :=
  paste_sections (pushSection_pullSection_baseChange b g h e w f)
    (pullSection_comp b (pushSection g f) (zeroUnit g K))
    (map_rightDerivedZeroUnit_comp_higherBaseChangeMapAb_zero b g h e w K)

/-- The base change comparison for the edge map in degree zero. -/
theorem edgeMap_baseChange_zero
    (K : Sheaf (smallEtaleTopology X) Ab.{u + 1}) (x : Sheaf.H.{u + 1} K 0) :
    edgeMap h 0 _ (etaleCohomologyPullback e (𝟙 ((smallEtalePullbackAb e).obj K)) 0 x) =
      pullSection b (edgeMap g 0 K x) ≫ (higherBaseChangeMapAb b g h e w 0).app K := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (sectionSource X) K).surjective x
  refine (congrArg (edgeMap h 0 ((smallEtalePullbackAb e).obj K)) (pullback_mk₀ e f)).trans ?_
  refine (edgeMap_mk₀ h (pullSection e f)).trans ?_
  refine (pushSection_baseChange_zero b g h e w f).trans ?_
  exact congrArg (fun s => pullSection b s ≫ (higherBaseChangeMapAb b g h e w 0).app K)
    (edgeMap_mk₀ g f).symm

end EtaleCohomology.Families
