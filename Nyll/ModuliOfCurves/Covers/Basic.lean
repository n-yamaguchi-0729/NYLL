/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Family
public import Nyll.SchemeTheory.FiniteEtale.Basic

/-!
# Cartesian finite étale covers on a category of test schemes

For each object of the indexing category choose a finite étale scheme over
its base scheme, compatibly with every morphism by cartesian squares.
A morphism of covers is a compatible family of arrows over the bases. In
particular it need not be an isomorphism. This construction also applies
when the test category is the category of objects of a stack.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry

universe u v w v' w'

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}}

/-- A finite étale scheme on each test object, with cartesian transitions. -/
structure Cover (r : D ⥤ Scheme.{u}) extends Family r where
  /-- Finiteness and étaleness are checked over each base scheme. -/
  finiteEtale : ∀ d, IsFiniteEtale (proj.app d)

namespace Cover

/-- A compatible map of the finite étale schemes. -/
@[ext]
structure Hom (X Y : Cover r) where
  /-- The maps commute with every transition. -/
  map : X.total ⟶ Y.total
  /-- Each component is a map over the given test scheme. -/
  over : ∀ d, map.app d ≫ Y.proj.app d = X.proj.app d

instance : Category (Cover r) where
  Hom := Hom
  id X := ⟨𝟙 X.total, fun d => Category.id_comp (X.proj.app d)⟩
  comp f g := ⟨f.map ≫ g.map, fun d => by
    rw [NatTrans.comp_app, Category.assoc, g.over, f.over]⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g k := Hom.ext (Category.assoc f.map g.map k.map)

/-- Evaluation at a test object uses the NYLL category of finite étale schemes. -/
def evaluation (r : D ⥤ Scheme.{u}) (d : D) : Cover r ⥤ FiniteEtale (r.obj d) where
  obj X := @FiniteEtale.mk _ _ (X.proj.app d) (X.finiteEtale d)
  map f := MorphismProperty.Over.homMk (f.map.app d) (f.over d)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restrict all the schemes and all the transition maps by precomposition. -/
def restrict (r : D ⥤ Scheme.{u}) {E : Type w'} [Category.{v'} E] (y : E ⥤ D) :
    Cover r ⥤ Cover (y ⋙ r) where
  obj X := ⟨X.toFamily.reindex y, fun e => X.finiteEtale (y.obj e)⟩
  map f := ⟨Functor.whiskerLeft y f.map, fun e => f.over (y.obj e)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem restrict_evaluation {E : Type w'} [Category.{v'} E] (y : E ⥤ D) (e : E) :
    restrict r y ⋙ evaluation (y ⋙ r) e = evaluation r (y.obj e) := rfl

end Cover

end Nyll.ModuliOfCurves
