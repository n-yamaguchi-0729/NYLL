/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cofinality

/-!
# Levelwise constructions

Natural transformations between inverse diagrams give strict maps with
identity index functor. Levelwise isomorphisms remain isomorphisms after
any cofinal change of index.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

section

variable (I : Type w) [Category.{t} I] [IsCofiltered I] (C : Type u) [Category.{v} C]

/-- Form the pro-object of a cofiltered diagram functorially. -/
def ofFunctor : (I ⥤ C) ⥤ Pro.{w, t} C where
  obj := of
  map φ := strict (𝟭 I) φ
  map_id _ := rfl
  map_comp _ _ := rfl

end

section

variable {I : Type w} [Category.{t} I] [IsCofiltered I] {F G : I ⥤ C}

/-- A levelwise map induces its specified representatives. -/
@[simp]
theorem ofFunctor_map_app (φ : F ⟶ G) (i : I) :
    ((ofFunctor I C).map φ).app i = (of F).stage i (φ.app i) := rfl

/-- Naturally isomorphic diagrams give isomorphic pro-objects. -/
def ofIso (e : F ≅ G) : of F ≅ of G :=
  (ofFunctor I C).mapIso e

/-- A compatible family of isomorphisms gives a pro-isomorphism. -/
def ofIsoOfComponents (e : ∀ i, F.obj i ≅ G.obj i)
    (h : ∀ {i j} (a : i ⟶ j), F.map a ≫ (e j).hom = (e i).hom ≫ G.map a) :
    of F ≅ of G :=
  ofIso (NatIso.ofComponents e h)

end

variable {X Y : Pro.{w, t} C}

/-- A strict map factors as reindexing followed by a levelwise map. -/
theorem strict_factor (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram) :
    (strict a φ : X ⟶ Y) =
      (X.reindexHom a : X ⟶ X.reindex a) ≫ (ofFunctor Y.I C).map φ := by
  refine hom_ext fun j ↦ ?_
  change X.stage (a.obj j) (φ.app j) = X.stage (a.obj j) (𝟙 _ ≫ φ.app j)
  rw [Category.id_comp]

/-- A levelwise isomorphism after cofinal reindexing gives a pro-isomorphism. -/
noncomputable def strictIso (a : Y.I ⥤ X.I) [a.Initial]
    (e : a ⋙ X.diagram ≅ Y.diagram) : X ≅ Y :=
  X.reindexIso a ≪≫ ofIso e

/-- The forward map of this isomorphism is the original strict map. -/
@[simp]
theorem strictIso_hom (a : Y.I ⥤ X.I) [a.Initial] (e : a ⋙ X.diagram ≅ Y.diagram) :
    (strictIso a e : X ≅ Y).hom = strict a e.hom :=
  (strict_factor a e.hom).symm

/-- A strict map is an isomorphism when its index functor is initial and
all its comparison maps are isomorphisms. -/
theorem isIso_strict (a : Y.I ⥤ X.I) [a.Initial] (φ : a ⋙ X.diagram ⟶ Y.diagram)
    [∀ i, IsIso (φ.app i)] : IsIso (strict a φ : X ⟶ Y) := by
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  rw [← asIso_hom φ, ← strictIso_hom]
  infer_instance

end EtaleHomotopy.Pro
