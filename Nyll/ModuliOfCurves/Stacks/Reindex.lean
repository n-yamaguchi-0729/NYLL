/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Comp
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.DiagonalFibre
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverCompare

/-!
# Base change for a presheaf of markings

A presheaf M on the total category of an unmarked family assigns its
markings to each object. For a point y, an object of the 2-fiber product
includes an isomorphism from y to the underlying unmarked object. Pulling
the marking back by this isomorphism is an equivalence over the test
category. The inverse inserts the identity isomorphism.

We keep the base functors and both vertical 2-isomorphisms explicit so that
the comparison applies directly to representability by algebraic spaces.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Markings

open CategoryTheory CategoryTheory.TwoFibreProductOver
open CategoryTheory.PresheafOfCategories (elements_hom_ext elementsIsoOfBaseIso)
open CategoryTheory.TwoFibreProductOver.DiagonalFibre (VertHom isHomLift_eqToHom_of_id)

universe v₁ v₂ v₃ u₁ u₂ u₃ w

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {T : Type u₃} [Category.{v₃} T]

/-- A family together with a marking, with arrows preserving it under pullback. -/
abbrev El (M : Dᵒᵖ ⥤ Type w) := (presheafOfCategories (M ⋙ typeToCat)).obj

/-- Projection forgetting the marking. -/
abbrev forget (M : Dᵒᵖ ⥤ Type w) : El M ⥤ D := (presheafOfCategories (M ⋙ typeToCat)).p

/-- The actual 2-fiber product along the given point of the unmarked category. -/
abbrev Fiber (p : D ⥤ C) (q : T ⥤ C) (y : T ⥤ D) (M : Dᵒᵖ ⥤ Type w) :=
  TwoFibreProductOver q (forget M ⋙ p) p y (forget M)

variable {p : D ⥤ C} {q : T ⥤ C} {y : T ⥤ D} (M : Dᵒᵖ ⥤ Type w)

/-- Transport a marking to the given point using the specified comparison. -/
def toElements (p : D ⥤ C) (q : T ⥤ C) (y : T ⥤ D) :
    Fiber p q y M ⥤ El (y.op ⋙ M) where
  obj A := ⟨A.x, Discrete.mk (M.map A.iso.hom.op A.y.fiber.as)⟩
  map {A B} u := ⟨u.a, Discrete.eqToHom (by
    have h : A.y.fiber.as = M.map u.b.base.op B.y.fiber.as := Discrete.eq_of_hom u.b.fiber
    have hw : y.map u.a ≫ B.iso.hom = A.iso.hom ≫ u.b.base := u.w
    change M.map A.iso.hom.op A.y.fiber.as =
      M.map (y.map u.a).op (M.map B.iso.hom.op B.y.fiber.as)
    rw [h]
    erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hw]
    rfl)⟩
  map_id _ := elements_hom_ext _ _ rfl
  map_comp _ _ := elements_hom_ext _ _ rfl

theorem isHomLift_forget {A B : El M} {U V : C} (f : U ⟶ V) (a : A ⟶ B)
    (h : p.IsHomLift f a.base) : (forget M ⋙ p).IsHomLift f a := by
  let : p.IsHomLift f ((forget M).map a) := h
  let : (forget M).IsHomLift ((forget M).map a) a := IsHomLift.map _ _
  exact IsHomLift.comp_functor (forget M) p f ((forget M).map a) a

variable (hy : y ⋙ p = q)

/-- A marking of the specified family yields a point of the 2-fiber product. -/
def ofElements : El (y.op ⋙ M) ⥤ Fiber p q y M where
  obj P :=
    { base := q.obj P.base
      x := P.base
      y := ⟨y.obj P.base, Discrete.mk P.fiber.as⟩
      hx := rfl
      hy := Functor.congr_obj hy P.base
      iso := Iso.refl _
      vertical := IsHomLift.id (Functor.congr_obj hy P.base) }
  map u :=
    { hbase := q.map u.base
      a := u.base
      b := ⟨y.map u.base, Discrete.eqToHom (Discrete.eq_of_hom u.fiber)⟩
      ha := IsHomLift.map q u.base
      hb := isHomLift_forget M _ _ (VertHom.isHomLift_map hy u.base)
      w := (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id P := Hom.ext' rfl (elements_hom_ext _ _ (y.map_id P.base))
  map_comp u v := Hom.ext' rfl (elements_hom_ext _ _ (y.map_comp u.base v.base))

theorem vertical_eqToHom {a b : D} (φ : a ⟶ b) {U V W : C} (h : p.IsHomLift (𝟙 U) φ)
    (e : V = W) (d : U = V) : p.IsHomLift (eqToHom e) φ := by
  subst V W
  exact h

/-- Restoring the transported marking changes the underlying family by the given iso. -/
def comparison (A : Fiber p q y M) :
    (ofElements M hy).obj ((toElements M p q y).obj A) ≅ A := by
  let P := (ofElements M hy).obj ((toElements M p q y).obj A)
  let e : P.y ≅ A.y := elementsIsoOfBaseIso A.iso rfl
  have hv := A.vertical
  have hi : p.IsHomLift (𝟙 A.base) A.iso.inv := by
    simpa only [IsIso.Iso.inv_hom] using IsHomLift.lift_id_inv_isIso p A.base A.iso.hom
  refine
    { hom :=
        { hbase := eqToHom A.hx
          a := 𝟙 A.x
          b := e.hom
          ha := isHomLift_eqToHom_of_id q (𝟙 A.x) rfl A.hx A.hx (IsHomLift.id rfl)
          hb := isHomLift_forget M _ _ (vertical_eqToHom A.iso.hom hv A.hx A.hx.symm)
          w := ?_ }
      inv :=
        { hbase := eqToHom A.hx.symm
          a := 𝟙 A.x
          b := e.inv
          ha := isHomLift_eqToHom_of_id q (𝟙 A.x) A.hx rfl A.hx.symm (IsHomLift.id rfl)
          hb := isHomLift_forget M _ _ (vertical_eqToHom A.iso.inv hi A.hx.symm rfl)
          w := ?_ }
      hom_inv_id := Hom.ext' (Category.id_comp _) e.hom_inv_id
      inv_hom_id := Hom.ext' (Category.id_comp _) e.inv_hom_id }
  · change y.map (𝟙 A.x) ≫ A.iso.hom = 𝟙 _ ≫ A.iso.hom
    rw [y.map_id]
  · change y.map (𝟙 A.x) ≫ 𝟙 _ = A.iso.hom ≫ A.iso.inv
    rw [y.map_id, Category.id_comp, A.iso.hom_inv_id]

/-- The natural comparison retains the identification specified in the 2-fiber product. -/
def comparisonIso : toElements M p q y ⋙ ofElements M hy ≅ 𝟭 (Fiber p q y M) :=
  NatIso.ofComponents (comparison M hy) (by
    intro A B u
    refine Hom.ext' ?_ (elements_hom_ext _ _ ?_)
    · change u.a ≫ 𝟙 B.x = 𝟙 A.x ≫ u.a
      rw [Category.comp_id, Category.id_comp]
    · exact u.w)

/-- Restricting along the identity leaves a prescribed marking unchanged. -/
def identityIso : ofElements M hy ⋙ toElements M p q y ≅ 𝟭 (El (y.op ⋙ M)) :=
  NatIso.ofComponents (fun P => elementsIsoOfBaseIso (Iso.refl P.base) (by
    change M.map (𝟙 (y.obj P.base)).op P.fiber.as = M.map (y.map (𝟙 P.base)).op P.fiber.as
    rw [y.map_id])) (by
      intro P Q u
      apply elements_hom_ext
      exact (Category.comp_id u.base).trans (Category.id_comp u.base).symm)

/-- Pulling back the forgetful functor along a test point restricts the presheaf. -/
def reindexEquivalence :
    StacksRepresentableCFG.EquivalenceOver
      (fst q (forget M ⋙ p) p y (forget M)) (forget (y.op ⋙ M)) where
  hom := ⟨toElements M p q y, rfl⟩
  inv := ⟨ofElements M hy, rfl⟩
  unitIso := (comparisonIso M hy).symm
  counitIso := identityIso M hy
  unit_over := by
    apply NatTrans.ext
    funext A
    rfl
  counit_over := by
    apply NatTrans.ext
    funext P
    rfl

end Nyll.ModuliOfCurves.Markings
