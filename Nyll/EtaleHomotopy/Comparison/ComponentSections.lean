/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Basic
public import Nyll.EtaleHomotopy.Hypercover.Index
public import Nyll.EtaleHomotopy.Rigid.Component
public import Nyll.EtaleHomotopy.Site.Cohomology
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Functions on connected components as an étale sheaf

A set or an abelian group determines a presheaf of functions on the connected
components of each étale open. On a levelwise locally noetherian base
the component opens give neighborhoods on which these functions are
constant. Étale descent follows by lifting points in pullback squares.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable (X : SimplicialObject Scheme.{u}) (A : Ab.{u + 1})

/-- Functions on the connected components of each étale open. -/
def componentSections : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1} where
  obj U := AddCommGrpCat.of (ConnectedComponents U.unop.left → A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s c ↦ s (schemeComponents.map f.unop.left c)
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id U := by
    ext s c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp f g := by
    ext s c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

variable {X A} {U V : EtaleOpen X}

theorem componentSections_map (f : U ⟶ V) (s : ConnectedComponents V.left → A)
    (x : U.left) :
    (componentSections X A).map f.op s (ConnectedComponents.mk x) =
      s (ConnectedComponents.mk (f.left x)) := rfl

/-- Set-valued functions on the connected components of each étale open. -/
def componentTypes (X : SimplicialObject Scheme.{u}) (S : Type (u + 1)) :
    (EtaleOpen X)ᵒᵖ ⥤ Type (u + 1) where
  obj U := ConnectedComponents U.unop.left → S
  map f := ↾fun s c ↦ s (schemeComponents.map f.unop.left c)
  map_id U := by
    ext s c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp f g := by
    ext s c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

variable {S : Type (u + 1)}

namespace ComponentSections

private theorem glue_points {R : Sieve U} (hR : R ∈ etaleTopology X U)
    (b : Presieve.FamilyOfElements (componentTypes X S) R.arrows)
    (hb : b.Compatible) :
    ∃ t : U.left → S, ∀ {V : EtaleOpen X} (f : V ⟶ U) (hf : R f) (x : V.left),
      t (f.left x) = b f hf (ConnectedComponents.mk x) := by
  choose W p hp y hy using (show ∀ x : U.left, ∃ (W : (X.obj U.level).Etale) (p : W ⟶ U.obj),
      R ((levelInclusion X U.level).map p) ∧ ∃ y : W.left, p.left y = x from hR)
  let i := levelInclusion X U.level
  refine ⟨fun x ↦ b (i.map (p x)) (hp x) (ConnectedComponents.mk (y x)), ?_⟩
  intro V f hf x
  let a := f.left x
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := (p a).left)
    x (y a) (hy a).symm
  have e := hb _ _ hf (hp a) (EtaleOpen.isPullback_baseChange f (p a)).w
  have e' : b f hf (ConnectedComponents.mk (pullback.fst f.left (p a).left z)) =
      b (i.map (p a)) (hp a) (ConnectedComponents.mk (pullback.snd f.left (p a).left z)) :=
    congrFun e (ConnectedComponents.mk z)
  rw [hz, hz'] at e'
  exact e'.symm

variable [LocallyNoetherianLevels X]

/-- Every étale open on a levelwise locally noetherian simplicial scheme
is locally noetherian. -/
theorem isLocallyNoetherian (U : EtaleOpen X) : IsLocallyNoetherian U.left := by
  have := LocallyNoetherianLevels.level (X := X) U.level
  exact LocallyOfFiniteType.isLocallyNoetherian U.hom

private theorem continuous_gluing [TopologicalSpace S] {R : Sieve U}
    (hR : R ∈ etaleTopology X U)
    (b : Presieve.FamilyOfElements (componentTypes X S) R.arrows)
    (t : U.left → S)
    (ht : ∀ {V : EtaleOpen X} (f : V ⟶ U) (hf : R f) (x : V.left),
      t (f.left x) = b f hf (ConnectedComponents.mk x)) : Continuous t := by
  rw [continuous_def]
  intro B _
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W, p, hp, y, rfl⟩ := hR x
  let i := levelInclusion X U.level
  have : IsLocallyNoetherian W.left := isLocallyNoetherian (i.obj W)
  refine ⟨p.left '' (componentOpen y : Set W.left), ?_, p.left.isOpenMap _ (componentOpen y).isOpen,
    y, mem_connectedComponent, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  have h : t (p.left z) = t (p.left y) :=
    (ht (i.map p) hp z).trans ((congrArg (b (i.map p) hp) (mem_componentOpen_iff.mp hz)).trans
      (ht (i.map p) hp y).symm)
  exact (show t (p.left z) ∈ B from h.symm ▸ (show t (p.left y) ∈ B from hx))

end ComponentSections

variable (X S) [LocallyNoetherianLevels X]

/-- Set-valued component functions satisfy descent on the simplicial étale site. -/
theorem componentTypes_isSheaf :
    Presheaf.IsSheaf (etaleTopology X) (componentTypes X S) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR b hb
  obtain ⟨t, ht⟩ := ComponentSections.glue_points hR b hb
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have h := ComponentSections.continuous_gluing hR b t ht
  refine ⟨h.connectedComponentsLift, ?_, ?_⟩
  · intro V f hf
    funext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ht f hf x
  · intro s hs
    funext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨W, p, hp, y, rfl⟩ := hR x
    let f := (levelInclusion X U.level).map p
    exact (congrFun (hs f hp) (ConnectedComponents.mk y)).trans (ht f hp y).symm

/-- Component functions satisfy descent on the simplicial étale site. -/
theorem componentSections_isSheaf (A : Ab.{u + 1}) :
    Presheaf.IsSheaf (etaleTopology X) (componentSections X A) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab) (componentTypes_isSheaf X A)

end EtaleHomotopy
