/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ComponentSections

/-!
# Trivializations on étale opens

A trivialization over an étale open gives one evaluation for each
connected component of every test object above the open. These
evaluations form a product cone, compatible with all restrictions.
A change of trivialization, or a map of sheaves, acts separately on
each component. This description works for sets and for abelian groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]

/-- A trivialization of a presheaf over one étale open, expressed by the
projections of the product of its fibers on the connected components. -/
structure EtaleFrame (F : (EtaleOpen X)ᵒᵖ ⥤ C) (W : EtaleOpen X) (A : C) where
  /-- Evaluation in the chosen coordinates. -/
  eval : ∀ {V : EtaleOpen X}, (V ⟶ W) → ConnectedComponents V.left → (F.obj (op V) ⟶ A)
  /-- Sections are exactly families indexed by the connected components. -/
  isLimit : ∀ {V : EtaleOpen X} (p : V ⟶ W), IsLimit (Fan.mk _ (eval p))
  /-- Restriction acts by precomposition on the connected components. -/
  naturality : ∀ {T V : EtaleOpen X} (g : T ⟶ V) (p : V ⟶ W)
    (x : ConnectedComponents T.left),
    F.map g.op ≫ eval (g ≫ p) x = eval p (schemeComponents.map g.left x)

namespace EtaleFrame

attribute [reassoc] naturality

variable {F G H : (EtaleOpen X)ᵒᵖ ⥤ C} {W W' W'' V T : EtaleOpen X} {A B D : C}
  (e : EtaleFrame F W A) (e' : EtaleFrame G W' B) (e'' : EtaleFrame H W'' D)

/-- The constant section in the chosen coordinates. -/
def const (p : V ⟶ W) : A ⟶ F.obj (op V) :=
  Fan.IsLimit.lift (e.isLimit p) (fun _ ↦ 𝟙 A)

@[reassoc]
theorem const_eval (p : V ⟶ W) (x : ConnectedComponents V.left) :
    e.const p ≫ e.eval p x = 𝟙 A :=
  Fan.IsLimit.fac (e.isLimit p) (fun _ ↦ 𝟙 A) x

instance (p : V ⟶ W) (x : ConnectedComponents V.left) : IsSplitEpi (e.eval p x) :=
  IsSplitEpi.mk' ⟨e.const p, e.const_eval p x⟩

theorem hom_ext (p : V ⟶ W) {R : C} {a b : R ⟶ F.obj (op V)}
    (h : ∀ x, a ≫ e.eval p x = b ≫ e.eval p x) : a = b :=
  Fan.IsLimit.hom_ext (e.isLimit p) _ _ h

/-- Restrict a trivialization to a smaller étale open. -/
def restrict (g : W' ⟶ W) : EtaleFrame F W' A where
  eval p := e.eval (p ≫ g)
  isLimit p := e.isLimit (p ≫ g)
  naturality f p x := by
    rw [Category.assoc f]
    exact e.naturality f (p ≫ g) x

/-- The coordinate of a coefficient morphism on a single component. -/
def coordinate (φ : F ⟶ G) (p : V ⟶ W) (q : V ⟶ W') (x : ConnectedComponents V.left) :
    A ⟶ B :=
  e.const p ≫ φ.app (op V) ≫ e'.eval q x

@[reassoc]
private theorem restrict_component (p : V ⟶ W) (x : ConnectedComponents V.left)
    (j : T ⟶ V) (h : ∀ y, schemeComponents.map j.left y = x) :
    e.eval p x ≫ e.const p ≫ F.map j.op = F.map j.op := by
  apply e.hom_ext (j ≫ p)
  intro y
  erw [Category.assoc, Category.assoc, e.naturality, h y, e.const_eval, Category.comp_id]

variable [LocallyNoetherianLevels X]

/-- Maps between trivialized presheaves act componentwise. -/
@[reassoc]
theorem eval_coordinate (φ : F ⟶ G) (p : V ⟶ W) (q : V ⟶ W')
    (x : ConnectedComponents V.left) :
    e.eval p x ≫ e.coordinate e' φ p q x = φ.app (op V) ≫ e'.eval q x := by
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe x
  have := ComponentSections.isLocallyNoetherian V
  let T := Scheme.Etale.mk ((componentOpen v).ι ≫ V.hom)
  let i : T ⟶ V.obj := MorphismProperty.Over.homMk (componentOpen v).ι rfl
  let j := (levelInclusion X V.level).map i
  let y := ConnectedComponents.mk (α := T.left) ⟨v, mem_connectedComponent⟩
  have h : ∀ z, schemeComponents.map j.left z = ConnectedComponents.mk v := by
    intro z
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe z
    exact mem_componentOpen_iff.mp t.property
  have a := (e'.naturality j q y).trans (congrArg (e'.eval q) (h y))
  unfold coordinate
  rw [← a, ← φ.naturality_assoc]
  exact e.restrict_component_assoc p _ j h _

/-- Composing coefficient maps composes the coordinate maps. -/
theorem coordinate_comp (φ : F ⟶ G) (ψ : G ⟶ H) (p : V ⟶ W) (q : V ⟶ W') (r : V ⟶ W'')
    (x : ConnectedComponents V.left) :
    e.coordinate e'' (φ ≫ ψ) p r x = e.coordinate e' φ p q x ≫ e'.coordinate e'' ψ q r x := by
  apply (cancel_epi (e.eval p x)).mp
  rw [eval_coordinate, eval_coordinate_assoc, eval_coordinate, NatTrans.comp_app, Category.assoc]

/-- Coordinates of a morphism are invariant under restriction of the test open. -/
theorem coordinate_restrict (φ : F ⟶ G) (p : V ⟶ W) (q : V ⟶ W')
    (g : T ⟶ V) (x : ConnectedComponents T.left) :
    e.coordinate e' φ (g ≫ p) (g ≫ q) x =
      e.coordinate e' φ p q (schemeComponents.map g.left x) := by
  let y : ConnectedComponents V.left := schemeComponents.map g.left x
  apply (cancel_epi (e.eval p y)).mp
  erw [eval_coordinate, ← e.naturality g p x, Category.assoc, eval_coordinate,
    φ.naturality_assoc, e'.naturality]

omit [LocallyNoetherianLevels X] in
/-- The identity in a single coordinate system. -/
theorem coordinate_id (p : V ⟶ W) (x : ConnectedComponents V.left) :
    e.coordinate e (𝟙 F) p p x = 𝟙 A := by
  unfold coordinate
  rw [NatTrans.id_app, Category.id_comp, const_eval]

/-- A change of coordinates on one connected component. -/
def transition (d : EtaleFrame F W' B) (p : V ⟶ W) (q : V ⟶ W')
    (x : ConnectedComponents V.left) : A ≅ B where
  hom := e.coordinate d (𝟙 F) p q x
  inv := d.coordinate e (𝟙 F) q p x
  hom_inv_id := by rw [← coordinate_comp, Category.id_comp, coordinate_id]
  inv_hom_id := by rw [← coordinate_comp, Category.id_comp, coordinate_id]

@[reassoc]
theorem eval_transition (d : EtaleFrame F W' B) (p : V ⟶ W) (q : V ⟶ W')
    (x : ConnectedComponents V.left) :
    e.eval p x ≫ (e.transition d p q x).hom = d.eval q x :=
  (e.eval_coordinate d (𝟙 F) p q x).trans (Category.id_comp _)

end EtaleFrame

end EtaleHomotopy
