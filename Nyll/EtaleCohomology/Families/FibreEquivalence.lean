/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.ConstantBaseChange
public import Nyll.EtaleCohomology.Families.PointEdge
public import Nyll.EtaleCohomology.Families.LiftedCohomology

/-!
# Evaluation at a geometric point

The edge map for a separably closed field is bijective. Transport
this equivalence across the coefficient lift and the base change map.
The characterization by composition does not involve the inverse map.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme Stacks.EtaleCohomology EtaleFundamentalGroups.Cohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

section

variable {C : Type*} [Category* C] [Preadditive C] {S U V : C}
    {H K : Type*} [Add H] [AddZeroClass K]
    (l : H ≃+ K) (d : K →+ (S ⟶ V)) (hd : Function.Bijective d) (p : U ⟶ V) [IsIso p]

-- Transport the edge equivalence along the inverse of a comparison map.
private def sectionEquiv : H ≃+ (S ⟶ U) :=
  (l.trans (AddEquiv.ofBijective d hd)).trans
    { toFun := fun x => x ≫ inv p
      invFun := fun y => y ≫ p
      left_inv := fun x => by
        dsimp only
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      right_inv := fun y => by
        dsimp only
        rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      map_add' := fun _ _ => Preadditive.add_comp .. }

private theorem sectionEquiv_comp (x : H) :
    sectionEquiv l d hd p x ≫ p = d (l x) := by
  change (d (l x) ≫ inv p) ≫ p = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X Y T : Scheme.{u}}
    (b : Spec (.of Ω) ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g) (i : ℕ) (A : AddCommGrpCat.{u})

/-- Sections of the pullback to a geometric point of a higher direct
image, still expressed with the lifted constant coefficients. -/
abbrev fibreSections :=
  sectionSource (Spec (.of Ω)) ⟶ (smallEtalePullbackAb b).obj
    (((smallEtalePushforwardAb g).rightDerived i).obj ((liftedConstant X).obj A))

variable [IsIso ((constantBaseChange b g h e w i).app A)]

/-- At a geometric point read a cohomology class as a fibre section,
using the inverse of the canonical base change morphism. -/
def fibreEquiv :=
  sectionEquiv
    (smallEtaleSheafHUliftAddEquiv T ((constantSheaf T.smallEtaleTopology _).obj A) i)
    (edgeMap h i ((liftedConstant T).obj A))
    (bijective_edgeMap_of_isSepClosed h ((liftedConstant T).obj A) i)
    ((constantBaseChange b g h e w i).app A)

/-- Characterization independent of the chosen inverse. -/
theorem fibreEquiv_comp (y : Sheaf.H.{u}
    ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj A) i) :
    fibreEquiv b g h e w i A y ≫ (constantBaseChange b g h e w i).app A =
      edgeMap h i ((liftedConstant T).obj A) (smallEtaleSheafHUliftAddEquiv T _ i y) :=
  sectionEquiv_comp
    (smallEtaleSheafHUliftAddEquiv T ((constantSheaf T.smallEtaleTopology _).obj A) i)
    (edgeMap h i ((liftedConstant T).obj A))
    (bijective_edgeMap_of_isSepClosed h ((liftedConstant T).obj A) i)
    ((constantBaseChange b g h e w i).app A) y

end EtaleCohomology.Families
