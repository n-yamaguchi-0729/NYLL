/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Equivalence
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Covers on a product with a groupoid

A cover on a product of a groupoid and a test category is a functor
from the groupoid to covers on the tests. There is no action on the
base. Taking the one-object groupoid of a group gives equivariant covers.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Prod

universe u v w v' w'

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}}
  {T : Type w'} [Groupoid.{v'} T]

/-- The diagram of total schemes of a cover. -/
def totalFunctor (r : D ⥤ Scheme.{u}) : Cover r ⥤ D ⥤ Scheme.{u} where
  obj X := X.total
  map f := f.map
  map_id _ := rfl
  map_comp _ _ := rfl

variable (X : Cover (CategoryTheory.Prod.snd T D ⋙ r))

/-- Restriction to each object of the groupoid and transport by the arrows. -/
def slices : T ⥤ Cover r where
  obj a := (restrict (CategoryTheory.Prod.snd T D ⋙ r) (Prod.sectR a D)).obj X
  map {a b} f :=
    { map := (Functor.curry.obj X.total).map f
      over := fun d => by
        have h := (X.cartesian (f ×ₘ 𝟙 d)).w
        change _ = _ ≫ r.map (𝟙 d) at h
        rw [r.map_id, Category.comp_id] at h
        exact h }
  map_id a := Hom.ext ((Functor.curry.obj X.total).map_id a)
  map_comp f g := Hom.ext ((Functor.curry.obj X.total).map_comp f g)

/-- Decompose covers on the product into diagrams of covers. -/
def split (r : D ⥤ Scheme.{u}) (T : Type w') [Groupoid.{v'} T] :
    Cover (CategoryTheory.Prod.snd T D ⋙ r) ⥤ T ⥤ Cover r where
  obj X := slices X
  map f :=
    { app := fun a => ⟨(Functor.curry.map f.map).app a, fun d => f.over (a, d)⟩
      naturality := fun _ _ g => Hom.ext ((Functor.curry.map f.map).naturality g) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F : T ⥤ Cover r)

/-- Each arrow of the groupoid induces an isomorphism over the identity at every test. -/
theorem horizontal {a b : T} (f : a ⟶ b) (d : D) :
    IsPullback ((F.map f).map.app d) ((F.obj a).proj.app d) ((F.obj b).proj.app d)
      (𝟙 (r.obj d)) := by
  have : IsIso ((F.map f).map.app d) :=
    inferInstanceAs (IsIso (((F ⋙ totalFunctor r).map f).app d))
  exact IsPullback.of_horiz_isIso ⟨((F.map f).over d).trans (Category.comp_id _).symm⟩

/-- Assemble a diagram of covers by composing the groupoid and test transitions. -/
def assemble : Cover (CategoryTheory.Prod.snd T D ⋙ r) where
  total := Functor.uncurry.obj (F ⋙ totalFunctor r)
  proj :=
    { app := fun p => (F.obj p.1).proj.app p.2
      naturality := fun p q f => by
        change ((F.map f.1).map.app p.2 ≫ (F.obj q.1).total.map f.2) ≫ _ = _
        rw [Category.assoc]
        rw [((F.obj q.1).cartesian f.2).w, ← Category.assoc, (F.map f.1).over]
        rfl }
  cartesian := by
    intro p q f
    have h := (horizontal F f.1 p.2).paste_horiz ((F.obj q.1).cartesian f.2)
    rw [Category.id_comp] at h
    exact h
  finiteEtale p := (F.obj p.1).finiteEtale p.2

variable {X} {Y : Cover (CategoryTheory.Prod.snd T D ⋙ r)} (t : slices X ⟶ slices Y)

/-- Componentwise maps assemble uniquely by the naturality of the two transitions. -/
def joinMap : X ⟶ Y where
  map :=
    { app := fun p => (t.app p.1).map.app p.2
      naturality := by
        intro p q f
        have h : X.total.map (f.1 ×ₘ 𝟙 p.2) ≫ (t.app q.1).map.app p.2 =
            (t.app p.1).map.app p.2 ≫ Y.total.map (f.1 ×ₘ 𝟙 p.2) :=
          congrArg (fun k => k.map.app p.2) (t.naturality f.1)
        have k : X.total.map (𝟙 q.1 ×ₘ f.2) ≫ (t.app q.1).map.app q.2 =
            (t.app q.1).map.app p.2 ≫ Y.total.map (𝟙 q.1 ×ₘ f.2) :=
          (t.app q.1).map.naturality f.2
        have fac : f = (f.1 ×ₘ 𝟙 p.2) ≫ (𝟙 q.1 ×ₘ f.2) :=
          Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm
        rw [fac, X.total.map_comp, Y.total.map_comp]
        erw [Category.assoc, k, ← Category.assoc, h, Category.assoc] }
  over p := (t.app p.1).over p.2

/-- All maps on the slices glue, with no choices. -/
def splitFullyFaithful (r : D ⥤ Scheme.{u}) (T : Type w') [Groupoid.{v'} T] :
    (split r T).FullyFaithful where
  preimage := fun {X Y} f => joinMap (X := X) (Y := Y) f
  preimage_map _ := rfl
  map_preimage _ := rfl

/-- Re-splitting the assembled family recovers the original diagram. -/
def splitAssembleIso : F ≅ slices (assemble F) :=
  NatIso.ofComponents (fun a => isoMk
    ((Functor.currying.unitIso.app (F ⋙ totalFunctor r)).app a)
    (fun _ => Category.id_comp _)) (fun f =>
      Hom.ext ((Functor.currying.unitIso.app (F ⋙ totalFunctor r)).hom.naturality f))

instance split_isEquivalence (r : D ⥤ Scheme.{u}) (T : Type w') [Groupoid.{v'} T] :
    (split r T).IsEquivalence where
  faithful := (splitFullyFaithful r T).faithful
  full := (splitFullyFaithful r T).full
  essSurj := ⟨fun F => ⟨assemble F, ⟨(splitAssembleIso F).symm⟩⟩⟩

end Nyll.ModuliOfCurves.Cover
