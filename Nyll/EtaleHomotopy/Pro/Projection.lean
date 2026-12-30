/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Constant

/-!
# Projections of a pro-object

Maps from a pro-object to a constant object factor through some
projection. Every pro-object is a limit of the constant objects
associated to its stages.
-/

@[expose] public section

open CategoryTheory Limits

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable {X Y : Pro.{w, t} C} {S T : C}

/-- Pulling back maps to a constant object agrees with composition. -/
theorem toConstEquiv_comp (f : X ⟶ Y) (g : Y ⟶ (const C).obj T) :
    toConstEquiv X T (f ≫ g) = f.pull (toConstEquiv Y T g) := rfl

/-- Postcomposition with constant maps agrees with postcomposition of classes. -/
theorem toConstEquiv_comp_const (f : X ⟶ (const C).obj S) (g : S ⟶ T) :
    toConstEquiv X T (f ≫ (const C).map g) = X.post g (toConstEquiv X S f) := rfl

/-- Projection to one stage, viewed as a constant pro-object. -/
def π (X : Pro.{w, t} C) (i : X.I) : X ⟶ (const C).obj (X.diagram.obj i) :=
  (toConstEquiv X _).symm (X.stage i (𝟙 _))

/-- Evaluation at a target stage is postcomposition with its projection. -/
@[simp]
theorem toConstEquiv_comp_π (f : X ⟶ Y) (j : Y.I) :
    toConstEquiv X _ (f ≫ Y.π j) = f.app j :=
  X.post_id _

/-- A stage map is the composite of a projection and a constant map. -/
@[simp]
theorem toConstEquiv_π_comp (i : X.I) (g : X.diagram.obj i ⟶ T) :
    toConstEquiv X T (X.π i ≫ (const C).map g) = X.stage i g := by
  change X.stage i (𝟙 _ ≫ g) = _
  rw [Category.id_comp]

/-- Every map to a constant object factors through a stage of the source. -/
theorem exists_factorization (f : X ⟶ (const C).obj T) :
    ∃ i g, X.π i ≫ (const C).map g = f := by
  obtain ⟨i, g, h⟩ := X.exists_stage (toConstEquiv X T f)
  exact ⟨i, g, (toConstEquiv X T).injective ((toConstEquiv_π_comp i g).trans h)⟩

/-- Projections detect equality of maps to a pro-object. -/
theorem hom_ext_π {f g : X ⟶ Y} (h : ∀ j, f ≫ Y.π j = g ≫ Y.π j) : f = g := by
  refine hom_ext fun j ↦ ?_
  rw [← toConstEquiv_comp_π, ← toConstEquiv_comp_π g, h]

/-- Projections are compatible with transition morphisms. -/
@[reassoc (attr := simp)]
theorem π_naturality {i j : X.I} (a : i ⟶ j) :
    X.π i ≫ (const C).map (X.diagram.map a) = X.π j := by
  apply (toConstEquiv X _).injective
  rw [toConstEquiv_π_comp]
  exact (congrArg (X.stage i) (Category.comp_id _).symm).trans (X.stage_refine a (𝟙 _))

/-- The canonical cone on the underlying inverse diagram in the pro-category. -/
def asLimitCone (X : Pro.{w, t} C) : Cone (X.diagram ⋙ const.{w, t} C) where
  pt := X
  π :=
    { app := X.π
      naturality := fun {_ _} a ↦ (Category.id_comp _).trans (π_naturality a).symm }

/-- A pro-object is the limit of its stages in the pro-category. -/
def asLimit (X : Pro.{w, t} C) : IsLimit X.asLimitCone where
  lift s := show s.pt ⟶ X from
    { app := fun i ↦ toConstEquiv s.pt _ (s.π.app i)
      naturality := fun a ↦ (toConstEquiv_comp_const _ _).symm.trans
        (congrArg (toConstEquiv s.pt _) (s.w a)) }
  fac s i := (toConstEquiv s.pt _).injective (toConstEquiv_comp_π _ i)
  uniq s f h := hom_ext (Y := X) fun i ↦ (toConstEquiv_comp_π f i).symm.trans
    (congrArg (toConstEquiv s.pt _) (h i))

end EtaleHomotopy.Pro
