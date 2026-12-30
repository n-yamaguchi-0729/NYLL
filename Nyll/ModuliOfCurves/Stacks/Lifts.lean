/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Reindex
public import StacksFrontier.CategoryTheory.FiberedCategory.ElementsMap

/-!
# Lift a fixed marking through a transformation

Given a diagram of objects with markings in N and a transformation
M ⟶ N, take the presheaf of M-markings mapping to the prescribed
N-markings. The comparison with the two-fiber is constructed over the
test category, including all identifications of underlying objects.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Markings

open CategoryTheory CategoryTheory.TwoFibreProductOver Opposite
open CategoryTheory.PresheafOfCategories (elementsMap elements_hom_ext elementsIsoOfBaseIso)
open CategoryTheory.TwoFibreProductOver.DiagonalFibre (VertHom isHomLift_eqToHom_of_id)

universe u v w u' v' t s

variable {D : Type w} [Category.{v} D] {C : Type u} [Category.{u'} C]
  {T : Type t} [Category.{v'} T] {M N : Dᵒᵖ ⥤ Type s} (α : M ⟶ N) (y : T ⥤ El N)

/-- The presheaf of lifts of the given markings. -/
def lifts : Tᵒᵖ ⥤ Type s where
  obj U := {m : M.obj (op (y.obj U.unop).base) //
    α.app _ m = (y.obj U.unop).fiber.as}
  map {U V} f := ↾fun m => ⟨M.map (y.map f.unop).base.op m.val, by
    rw [α.naturality_apply, m.property]
    exact (Discrete.eq_of_hom (y.map f.unop).fiber).symm⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro m
    apply Subtype.ext
    change M.map (y.map (𝟙 U.unop)).base.op m.val = m.val
    rw [y.map_id]
    exact M.map_id_apply _ m.val
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext
    intro m
    apply Subtype.ext
    change M.map (y.map (g.unop ≫ f.unop)).base.op m.val =
      M.map (y.map g.unop).base.op (M.map (y.map f.unop).base.op m.val)
    rw [y.map_comp]
    exact M.map_comp_apply (y.map f.unop).base.op (y.map g.unop).base.op m.val

namespace Lifts

variable {p : D ⥤ C} {q : T ⥤ C} {y}

/-- The two-fiber of the induced functor on categories of elements. -/
abbrev Product (p : D ⥤ C) (q : T ⥤ C) (y : T ⥤ El N) :=
  TwoFibreProductOver q (forget M ⋙ p) (forget N ⋙ p) y (elementsMap α)

theorem baseLift {A B : El N} (u : A ⟶ B) {U V : C} (f : U ⟶ V)
    (h : (forget N ⋙ p).IsHomLift f u) : p.IsHomLift f u.base := by
  cases h
  exact IsHomLift.map p _

/-- Transport a lift using the specified isomorphism of N-markings. -/
def toLifts (p : D ⥤ C) (q : T ⥤ C) (y : T ⥤ El N) :
    Product α p q y ⥤ El (lifts α y) where
  obj A := ⟨A.x, Discrete.mk ⟨M.map A.iso.hom.base.op A.y.fiber.as, by
    have he : (y.obj A.x).fiber.as =
        N.map A.iso.hom.base.op (α.app (op A.y.base) A.y.fiber.as) :=
      Discrete.eq_of_hom A.iso.hom.fiber
    erw [α.naturality_apply]
    exact he.symm⟩⟩
  map {A B} u := ⟨u.a, Discrete.eqToHom (by
    apply Subtype.ext
    have h : A.y.fiber.as = M.map u.b.base.op B.y.fiber.as := Discrete.eq_of_hom u.b.fiber
    have hw : (y.map u.a).base ≫ B.iso.hom.base = A.iso.hom.base ≫ u.b.base :=
      congrArg (fun v => (forget N).map v) u.w
    change M.map A.iso.hom.base.op A.y.fiber.as =
      M.map (y.map u.a).base.op (M.map B.iso.hom.base.op B.y.fiber.as)
    rw [h]
    erw [← M.map_comp_apply, ← M.map_comp_apply, ← op_comp, ← op_comp, hw]
    rfl)⟩
  map_id _ := elements_hom_ext _ _ rfl
  map_comp _ _ := elements_hom_ext _ _ rfl

variable (hy : y ⋙ (forget N ⋙ p) = q)

/-- A lift is a marked object equipped with its identity comparison on the base. -/
def ofLifts : El (lifts α y) ⥤ Product α p q y where
  obj P :=
    { base := q.obj P.base
      x := P.base
      y := ⟨(y.obj P.base).base, Discrete.mk P.fiber.as.val⟩
      hx := rfl
      hy := Functor.congr_obj hy P.base
      iso := elementsIsoOfBaseIso (Iso.refl _) (by
        change _ = N.map (𝟙 (op (y.obj P.base).base)) (α.app _ P.fiber.as.val)
        rw [N.map_id_apply, P.fiber.as.property])
      vertical := isHomLift_forget N _ _ (IsHomLift.id (Functor.congr_obj hy P.base)) }
  map u :=
    { hbase := q.map u.base
      a := u.base
      b := ⟨(y.map u.base).base, Discrete.eqToHom
        (congrArg Subtype.val (Discrete.eq_of_hom u.fiber))⟩
      ha := IsHomLift.map q u.base
      hb := isHomLift_forget M _ _ (baseLift (y.map u.base) _
        (VertHom.isHomLift_map hy u.base))
      w := elements_hom_ext _ _
        ((Category.comp_id (y.map u.base).base).trans (Category.id_comp _).symm) }
  map_id P := Hom.ext' rfl (elements_hom_ext _ _ (congrArg (fun v => (forget N).map v)
    (y.map_id P.base)))
  map_comp u v := Hom.ext' rfl (elements_hom_ext _ _ (congrArg (fun a => (forget N).map a)
    (y.map_comp u.base v.base)))

/-- The chosen isomorphism in the two-fiber recovers the original lift. -/
def comparison (A : Product α p q y) :
    (ofLifts α hy).obj ((toLifts α p q y).obj A) ≅ A := by
  let P := (ofLifts α hy).obj ((toLifts α p q y).obj A)
  let e : P.y ≅ A.y := elementsIsoOfBaseIso ((forget N).mapIso A.iso) rfl
  have hv := A.vertical
  have hi : (forget N ⋙ p).IsHomLift (𝟙 A.base) A.iso.inv := by
    simpa only [IsIso.Iso.inv_hom] using
      IsHomLift.lift_id_inv_isIso (forget N ⋙ p) A.base A.iso.hom
  refine
    { hom :=
        { hbase := eqToHom A.hx
          a := 𝟙 A.x
          b := e.hom
          ha := isHomLift_eqToHom_of_id q (𝟙 A.x) rfl A.hx A.hx (IsHomLift.id rfl)
          hb := isHomLift_forget M _ _ (baseLift A.iso.hom _
            (vertical_eqToHom A.iso.hom hv A.hx A.hx.symm))
          w := ?_ }
      inv :=
        { hbase := eqToHom A.hx.symm
          a := 𝟙 A.x
          b := e.inv
          ha := isHomLift_eqToHom_of_id q (𝟙 A.x) A.hx rfl A.hx.symm (IsHomLift.id rfl)
          hb := isHomLift_forget M _ _ (baseLift A.iso.inv _
            (vertical_eqToHom A.iso.inv hi A.hx.symm rfl))
          w := ?_ }
      hom_inv_id := Hom.ext' (Category.id_comp _) e.hom_inv_id
      inv_hom_id := Hom.ext' (Category.id_comp _) e.inv_hom_id }
  · apply elements_hom_ext
    change (y.map (𝟙 A.x)).base ≫ A.iso.hom.base = 𝟙 _ ≫ A.iso.hom.base
    rw [y.map_id]
    rfl
  · apply elements_hom_ext
    change (y.map (𝟙 A.x)).base ≫ 𝟙 _ = A.iso.hom.base ≫ A.iso.inv.base
    rw [y.map_id, Category.comp_id]
    exact ((forget N).mapIso A.iso).hom_inv_id.symm

/-- Restoring the original marking gives a natural isomorphism. -/
def comparisonIso : toLifts α p q y ⋙ ofLifts α hy ≅ 𝟭 (Product α p q y) :=
  NatIso.ofComponents (comparison α hy) (by
    intro A B u
    refine Hom.ext' ?_ (elements_hom_ext _ _ ?_)
    · exact (Category.comp_id u.a).trans (Category.id_comp _).symm
    · exact congrArg (fun v => (forget N).map v) u.w)

/-- The inverse construction has identity effect on the chosen lifts. -/
def identityIso : ofLifts α hy ⋙ toLifts α p q y ≅ 𝟭 (El (lifts α y)) :=
  NatIso.ofComponents (fun P => elementsIsoOfBaseIso (Iso.refl P.base) (by
    apply Subtype.ext
    change M.map (𝟙 (y.obj P.base).base).op P.fiber.as.val =
      M.map (y.map (𝟙 P.base)).base.op P.fiber.as.val
    rw [y.map_id]
    rfl)) (by
      intro P Q u
      exact elements_hom_ext _ _ ((Category.comp_id u.base).trans (Category.id_comp _).symm))

/-- The two-fiber of a transformation is the category of elements of its lift presheaf. -/
def equivalence :
    StacksRepresentableCFG.EquivalenceOver
      (fst q (forget M ⋙ p) (forget N ⋙ p) y (elementsMap α)) (forget (lifts α y)) where
  hom := ⟨toLifts α p q y, rfl⟩
  inv := ⟨ofLifts α hy, rfl⟩
  unitIso := (comparisonIso α hy).symm
  counitIso := identityIso α hy
  unit_over := by
    apply NatTrans.ext
    funext A
    rfl
  counit_over := by
    apply NatTrans.ext
    funext P
    rfl

end Lifts

end Nyll.ModuliOfCurves.Markings
