/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Equivariant
public import Nyll.ModuliOfCurves.Covers.ProductGroup
public import Nyll.ModuliOfCurves.Covers.GaloisCategory

/-!
# Finite étale covers with a constant group factor

The first factor of the product of fiber groups is inertia.
The map induced by the projection of tests really is projection to
the second factor. The trivial object gives a section.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.FiniteActions

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

universe u v w

variable (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u}) (d : D)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ r.obj d)

local notation "s" => (SingleObj.star G, d)
local notation "F" => Cover.fiber r d z
local notation "P" => CategoryTheory.Prod.snd (SingleObj G) D

/-- The fiber group on the product with the one-object groupoid. -/
def equivariantProduct : G × Aut F ≃ₜ* Aut (Cover.fiber (test G r) s z) :=
  (productGroup G F).trans
    (autEquivOfCompIsoOfEquivalence (Cover.split r (SingleObj G)) (Iso.refl _))

theorem equivariantProduct_app (g : G) (a : Aut F) (X : Cover (test G r)) :
    (equivariantProduct G r d z (g, a)).asIso.hom.app X =
      a.asIso.hom.app ((Cover.slices X).obj (SingleObj.star G)) ≫
        (F).map ((Cover.slices X).map (show SingleObj.star G ⟶ SingleObj.star G from g)) := by
  change 𝟙 _ ≫ (productGroup G F (g, a)).asIso.hom.app (Cover.slices X) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, productGroup_apply, productAction_app]

theorem equivariantProduct_inertia (g : G) :
    equivariantProduct G r d z (g, 1) =
      Cover.inertia (test G r) s z (stabilizer G r d g) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rw [equivariantProduct_app]
  exact Category.id_comp _

theorem equivariantProduct_section (a : Aut F) :
    equivariantProduct G r d z (1, a) =
      Cover.map (test G r) (Prod.sectR (SingleObj.star G) D) d z a := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  refine (equivariantProduct_app G r d z 1 a X).trans ?_
  refine Eq.trans ?_ (Cover.map_app (test G r) (Prod.sectR (SingleObj.star G) D) d z a X).symm
  have h : (F).map ((Cover.slices X).map (𝟙 (SingleObj.star G))) = 𝟙 _ :=
    (Cover.slices X ⋙ F).map_id _
  exact (congrArg (a.asIso.hom.app ((Cover.slices X).obj (SingleObj.star G)) ≫ ·) h).trans
    (Category.comp_id _)

theorem equivariantProduct_projection (g : G) (a : Aut F) :
    Cover.map r P s z (equivariantProduct G r d z (g, a)) = a := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rw [Cover.map_app, equivariantProduct_app]
  let T := Cover.slices ((Cover.restrict r P).obj X)
  have h : T.map (show SingleObj.star G ⟶ SingleObj.star G from g) = 𝟙 X := by
    apply Cover.Hom.ext
    apply NatTrans.ext
    funext b
    exact X.total.map_id b
  change a.asIso.hom.app X ≫ (F).map (T.map (show SingleObj.star G ⟶ SingleObj.star G from g)) = _
  rw [h]
  exact (congrArg (a.asIso.hom.app X ≫ ·) ((F).map_id X)).trans (Category.comp_id _)

end Nyll.ModuliOfCurves.FiniteActions
