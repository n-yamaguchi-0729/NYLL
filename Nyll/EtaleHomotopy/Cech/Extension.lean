/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Index
public import Nyll.EtaleHomotopy.Cech.VertexExtension
public import Nyll.EtaleHomotopy.Hypercover.Refinement
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Restriction to vertices and extension by terminal matching covers

Restriction from rigid hypercovers to rigid simplicial coverings has a fully
faithful right adjoint. In particular it is initial. Cofilteredness of the
index category of Čech nerves follows by restricting common refinements.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RC

variable {P : PointFamily.{u}} {X Y : SimplicialObject Scheme.{u}}

/-- The positive-degree rigid extension with prescribed vertices. -/
structure IsExtension (V : RC P X) (U : HRR P X) : Prop where
  /-- Rowwise universal property. -/
  row (s : SimplexCategoryᵒᵖ) : (U.row s).IsVertexExtension (V.cover s)
  /-- The prescribed initial stage of the extension. -/
  init (s : SimplexCategoryᵒᵖ) :
    (U.row s).trunc 1 = RigidDiagram.vertexStage (V.cover s)

variable [LocallyNoetherianLevels X]

private theorem exists_horizontal (V : RC P X) (R : ∀ s, RigidHypercover P (X.obj s))
    (h : ∀ s, (R s).IsVertexExtension (V.cover s))
    {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) : Nonempty ((R s).Hom (R t) (X.map a)) := by
  have := LocallyNoetherianLevels.level (X := X) s
  refine (h t).lift (R s) (h s).pointed (X.map a) fun _ => ?_
  obtain ⟨g, hg⟩ := (h s).proj trivial
  have e := hg.comp (V.isHom a)
  rw [Category.id_comp] at e
  exact ⟨_, e⟩

/-- The extensions of the rows form a rigid hypercover of the simplicial scheme. -/
theorem exists_extension (V : RC P X) : ∃ U : HRR P X, V.IsExtension U := by
  have aux (s : SimplexCategoryᵒᵖ) : ∃ U : RigidHypercover P (X.obj s),
      U.IsVertexExtension (V.cover s) ∧ U.trunc 1 = RigidDiagram.vertexStage (V.cover s) := by
    have := LocallyNoetherianLevels.level (X := X) s
    exact RigidDiagram.exists_vertexExtension _
  choose R h e using aux
  exact ⟨{ row := R
           map := fun a => Classical.choice (exists_horizontal V R h a)
           pointed := fun s => (h s).pointed }, h, e⟩

/-- The extension of a rigid covering by terminal matching covers. -/
def extend (V : RC P X) : HRR P X := V.exists_extension.choose

theorem isExtension_extend (V : RC P X) : V.IsExtension V.extend :=
  V.exists_extension.choose_spec

/-- The canonical map of the vertices of an extension to the given covering. -/
def extendProj (V : RC P X) : V.extend.vertices ⟶ V where
  app s := ((V.isExtension_extend.row s).proj trivial).choose
  isHom s := ((V.isExtension_extend.row s).proj trivial).choose_spec

/-- The original covering maps back to each row of its extension. -/
theorem exists_vertex_section (V : RC P X) (s : SimplexCategoryᵒᵖ) :
    ∃ g, (V.cover s).IsHom (V.extend.vertices.cover s) (𝟙 _) g := by
  change ∃ g, (V.cover s).IsHom
    (((V.extend.row s).trunc 1).vertexCover Nat.zero_lt_one) (𝟙 _) g
  rw [V.isExtension_extend.init]
  exact ⟨_, RigidDiagram.vertexStage_section _⟩

/-- Taking vertices recovers the original rigid covering up to its unique isomorphism. -/
def vertexIso (V : RC P X) : V.extend.vertices ≅ V where
  hom := V.extendProj
  inv :=
    { app := fun s => (V.exists_vertex_section s).choose
      isHom := fun s => (V.exists_vertex_section s).choose_spec }
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

variable [LocallyNoetherianLevels Y] {U : HRR P X} {V : RC P Y} {f : X ⟶ Y}

/-- Extend a map on vertices uniquely over the prescribed base map. -/
def extendLift (φ : U.vertices.OverHom V f) : U.OverHom V.extend f where
  app s := by
    have := LocallyNoetherianLevels.level (X := X) s
    exact Classical.choice ((V.isExtension_extend.row s).lift (U.row s) (U.pointed s)
      (f.app s) (fun _ => ⟨_, φ.isHom s⟩))

/-- The universal property of extension, for arbitrary maps of bases. -/
def extendEquiv (U : HRR P X) (V : RC P Y) (f : X ⟶ Y) :
    U.vertices.OverHom V f ≃ U.OverHom V.extend f where
  toFun := extendLift
  invFun φ := postcomp (HRR.verticesMap φ) V.extendProj
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- A map between rigid coverings extends to their rigid hypercovers. -/
def extendMap {A : RC P X} (φ : A.OverHom V f) : A.extend.OverHom V.extend f :=
  extendLift (precomp A.extendProj φ)

/-- Extension as a functor. -/
def extension (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u})
    [LocallyNoetherianLevels X] : RC P X ⥤ HRR P X where
  obj := extend
  map i := extendMap (overId i)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The adjunction between taking vertices and rigid extension. -/
def vertexAdjunction (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u})
    [LocallyNoetherianLevels X] : HRR.vertexFunctor P X ⊣ extension P X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun U V => extendEquiv U V (𝟙 X)
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (HRR.vertexFunctor P X).Initial :=
  Functor.initial_of_adjunction (vertexAdjunction P X)

instance : (extension P X).Full where
  map_surjective {V W} i :=
    ⟨V.vertexIso.inv ≫ HRR.verticesMap (HRR.overId i) ≫ W.extendProj, Subsingleton.elim _ _⟩

instance : (extension P X).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Two rigid coverings admit a common rigid refinement. -/
theorem exists_refinement (V W : RC P X) :
    ∃ A : RC P X, Nonempty (A ⟶ V) ∧ Nonempty (A ⟶ W) := by
  obtain ⟨A, ⟨i⟩, ⟨j⟩⟩ := HRR.exists_refinement V.extend W.extend
  exact ⟨A.vertices, ⟨(HRR.vertexFunctor P X).map i ≫ V.extendProj⟩,
    ⟨(HRR.vertexFunctor P X).map j ≫ W.extendProj⟩⟩

instance : IsCofiltered (RC P X) where
  nonempty := (HRR.nonempty P X).map HRR.vertices
  cone_objs V W := by
    obtain ⟨A, ⟨i⟩, ⟨j⟩⟩ := exists_refinement V W
    exact ⟨A, i, j, trivial⟩
  cone_maps V _ _ _ := ⟨V, 𝟙 _, Subsingleton.elim _ _⟩

end RC

end EtaleHomotopy
