/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.EdgeSquare
public import Nyll.EtaleCohomology.Families.PointEdge

/-!
# Restriction to a geometric fibre over an affine curve

Identify the image of restriction from the total space in the
cohomology of a geometric fibre. This step separates the edge argument
from the identification of the stalk by proper base change.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z T : Scheme.{u}} (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g) {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}}
    {M : Sheaf (smallEtaleTopology T) Ab.{u + 1}}
    (a : (smallEtalePullbackAb e).obj K ⟶ M)

/-- Pull back a class with a coefficient comparison on the new space. -/
theorem edgeMap_pullback (n : ℕ) (x : Sheaf.H.{u + 1} K n) :
    edgeMap h n M (etaleCohomologyPullback e a n x) =
      pullSection b (edgeMap g n K x) ≫ (higherBaseChangeMapAb b g h e w n).app K ≫
        ((smallEtalePushforwardAb h).rightDerived n).map a := by
  have eq : etaleCohomologyPullback e a n x =
      (etaleCohomologyPullback e (𝟙 ((smallEtalePullbackAb e).obj K)) n x).comp (Ext.mk₀ a)
        (add_zero n) := by
    rw [etaleCohomologyPullback_comp_mk₀, Category.id_comp]
  rw [eq, edgeMap_naturality, edgeMap_baseChange b g h e w, Category.assoc]

variable {k Ω : Type u} [Field k] [IsSepClosed k] [Field Ω] [IsSepClosed Ω]

/-- A class on a geometric fibre comes from the total space if and only
if its edge section comes from a global section of the higher direct
image via the base change map. No properness is needed for this form. -/
theorem mem_range_fibreRestriction_iff (b : Spec (.of Ω) ⟶ Y)
    (g : X ⟶ Y) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X) (w : h ≫ b = e ≫ g)
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine Y]
    (hd : topologicalKrullDim Y ≤ (1 : ℕ)) {N : ℕ} (hN : 0 < N)
    (hK : N • 𝟙 K = 0) (a : (smallEtalePullbackAb e).obj K ⟶ M)
    (n : ℕ) (y : Sheaf.H.{u + 1} M n) :
    y ∈ Set.range (etaleCohomologyPullback e a n) ↔
      ∃ s : sectionSource Y ⟶ ((smallEtalePushforwardAb g).rightDerived n).obj K,
        pullSection b s ≫ (higherBaseChangeMapAb b g h e w n).app K ≫
          ((smallEtalePushforwardAb h).rightDerived n).map a = edgeMap h n M y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨edgeMap g n K x, (edgeMap_pullback b g h e w a n x).symm⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, rfl⟩ := surjective_edgeMap_of_affineCurve g p hd hN K hK n s
    exact ⟨x, (bijective_edgeMap_of_isSepClosed h M n).injective
      ((edgeMap_pullback b g h e w a n x).trans hs)⟩

end EtaleCohomology.Families
