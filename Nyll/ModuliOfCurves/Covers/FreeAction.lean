/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.FiniteActions
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.FintypeCat

/-!
# Free finite actions in a category with finite coproducts

The free action on A has one copy of A per element of the group.
A functor preserving finite coproducts sees the disjoint union of
the underlying finite sets, with the indicated labels.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.FiniteActions

open CategoryTheory CategoryTheory.Limits

universe u v w

variable (G : Type u) [Group G] [Finite G] {C : Type w} [Category.{v} C]
  [HasFiniteCoproducts C]

/-- The underlying object of the free action. -/
abbrev copies (A : C) := ∐ fun _ : G => A

/-- The inclusion of one copy of the generating object. -/
abbrev copy (A : C) (g : G) : A ⟶ copies G A := Sigma.ι (fun _ : G => A) g

/-- Left multiplication permutes the summands. -/
def shift (A : C) (g : G) : copies G A ⟶ copies G A :=
  Sigma.desc (fun h => copy G A (g * h))

theorem copy_shift (A : C) (g h : G) :
    copy G A h ≫ shift G A g = copy G A (g * h) :=
  Sigma.ι_comp_desc _ _

/-- The free G-object. -/
def free (A : C) : SingleObj G ⥤ C where
  obj _ := copies G A
  map g := shift G A g
  map_id _ := by
    apply Sigma.hom_ext
    intro h
    change copy G A h ≫ shift G A 1 = copy G A h ≫ 𝟙 _
    rw [copy_shift, one_mul, Category.comp_id]
  map_comp f g := by
    apply Sigma.hom_ext
    intro h
    change copy G A h ≫ shift G A (g * f) = copy G A h ≫ shift G A f ≫ shift G A g
    rw [copy_shift, ← Category.assoc, copy_shift, copy_shift, mul_assoc]

variable {G} {A : C} (X : SingleObj G ⥤ C) (f : A ⟶ X.obj (SingleObj.star G))

/-- Extend the chosen map on the unit summand by equivariance. -/
def extend : free G A ⟶ X :=
  SingleObj.natTrans (Sigma.desc (fun g : G => f ≫ X.map g)) (by
    intro g
    apply Sigma.hom_ext
    intro h
    change copy G A h ≫ shift G A g ≫ _ = copy G A h ≫ _ ≫ X.map g
    rw [← Category.assoc, copy_shift, ← Category.assoc (copy G A h)]
    unfold copy
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.assoc, ← X.map_comp]
    rfl)

theorem copy_extend (g : G) :
    copy G A g ≫ (extend X f).app (SingleObj.star G) = f ≫ X.map g :=
  Sigma.ι_comp_desc _ _

variable (G) (F : C ⥤ FintypeCat.{u}) [PreservesFiniteCoproducts F]

/-- Fibers of the free object remember the label and the original point. -/
def copyEquiv (A : C) : ((_ : G) × (F.obj A : Type u)) ≃ F.obj (copies G A) := by
  let T := F ⋙ FintypeCat.incl
  let U := fun _ : G => A
  let e := (Types.coproductIso.{u, u} (fun g => T.obj (U g))).symm ≪≫
    asIso (sigmaComparison T U)
  exact e.toEquiv

omit [Group G] in
theorem copyEquiv_apply (A : C) (g : G) (x : F.obj A) :
    copyEquiv G F A ⟨g, x⟩ = F.map (copy G A g) x := by
  let T := F ⋙ FintypeCat.incl
  let U := fun _ : G => A
  have h := Types.coproductIso_mk_comp_inv.{u, u} (fun k => T.obj (U k)) g
  exact ConcreteCategory.congr_hom
    ((congrArg (· ≫ sigmaComparison T U) h).trans (ι_comp_sigmaComparison T U g)) x

omit [PreservesFiniteCoproducts F] in
theorem map_copy_extend (g : G) (x : F.obj A) :
    F.map ((extend X f).app (SingleObj.star G)) (F.map (copy G A g) x) =
      F.map (X.map g) (F.map f x) := by
  exact ConcreteCategory.congr_hom ((F.map_comp _ _).symm.trans
    ((congrArg F.map (copy_extend X f g)).trans (F.map_comp _ _))) x

end Nyll.ModuliOfCurves.FiniteActions
