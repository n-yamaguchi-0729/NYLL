/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Diagram

/-!
# Matching schemes in the small étale site

The value of the relative coskeleton in degree `n` is a finite limit over
all operators `[m] → [n]` with `m < n`. Computing this limit in the small
étale site makes étaleness over the base automatic. Its universal property
still holds for arbitrary test schemes over the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

/-- Indexing category of the matching diagram, in the direction of restriction. -/
def BoundaryIndex (n : ℕ) := Σ m : Fin n, ⦋m.val⦌ ⟶ ⦋n⦌

namespace BoundaryIndex

variable {n : ℕ}

/-- Source dimension of a boundary operator. -/
def dim (a : BoundaryIndex n) := a.1.val

/-- The corresponding operator of simplices. -/
def opMap (a : BoundaryIndex n) : ⦋a.dim⦌ ⟶ ⦋n⦌ := a.2

theorem lt (a : BoundaryIndex n) : a.dim < n := a.1.isLt

/-- An operator with strictly smaller source dimension. -/
def mk {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (h : m < n) : BoundaryIndex n := ⟨⟨m, h⟩, a⟩

/-- Restrictions between operators. -/
def Hom (a b : BoundaryIndex n) :=
  {f : ⦋b.dim⦌ ⟶ ⦋a.dim⦌ // f ≫ a.opMap = b.opMap}

instance : SmallCategory (BoundaryIndex n) where
  Hom := Hom
  id a := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨g.val ≫ f.val, by rw [Category.assoc, f.property, g.property]⟩
  id_comp f := Subtype.ext (Category.comp_id _)
  comp_id f := Subtype.ext (Category.id_comp _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _).symm

instance : FinCategory (BoundaryIndex n) where
  fintypeObj := by unfold BoundaryIndex; exact Fintype.ofFinite _
  fintypeHom a b := by change Fintype (Hom a b); unfold Hom; exact Fintype.ofFinite _

end BoundaryIndex

variable {X S : Scheme.{u}} {n : ℕ} (U : EtaleDiagram X (belowDegree n))

/-- The diagram defining the `n`-th matching scheme in the étale site. -/
def matchingDiagram : BoundaryIndex n ⥤ X.Etale where
  obj a := Scheme.Etale.mk (U.π a.dim a.lt)
  map {a b} f := MorphismProperty.Over.homMk (U.map f.val b.lt a.lt) (U.map_π f.val b.lt a.lt)
  map_id a := by
    apply (Scheme.Etale.forget X).map_injective
    exact Over.OverMorphism.ext (U.map_id a.dim a.lt)
  map_comp {a b c} f g := by
    apply (Scheme.Etale.forget X).map_injective
    exact Over.OverMorphism.ext (U.map_comp g.val f.val c.lt b.lt a.lt)

/-- The matching cone, viewed over the base scheme. -/
def matchingCone : Cone (U.matchingDiagram ⋙ Scheme.Etale.forget X) :=
  (Scheme.Etale.forget X).mapCone (limit.cone U.matchingDiagram)

/-- The cone has the universal property even for maps from non-étale test schemes. -/
def matchingIsLimit : IsLimit U.matchingCone :=
  isLimitOfPreserves (Scheme.Etale.forget X) (limit.isLimit U.matchingDiagram)

/-- The scheme representing compatible boundaries. -/
def matching : Scheme.{u} := U.matchingCone.pt.left

/-- Projection to the base. -/
def matchingπ : U.matching ⟶ X := U.matchingCone.pt.hom

instance : Etale U.matchingπ := (limit U.matchingDiagram).prop

/-- The map evaluating a boundary on a smaller simplex. -/
def face {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) : U.matching ⟶ U.obj m hm :=
  (U.matchingCone.π.app (.mk a hm)).left

@[reassoc (attr := simp)]
theorem face_π {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    U.face a hm ≫ U.π m hm = U.matchingπ :=
  Over.w (U.matchingCone.π.app (.mk a hm))

@[reassoc]
theorem face_map {l m : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (hl : l < n) (hm : m < n) :
    U.face b hm ≫ U.map a hl hm = U.face (a ≫ b) hl := by
  let f : BoundaryIndex.mk b hm ⟶ BoundaryIndex.mk (a ≫ b) hl := ⟨a, rfl⟩
  exact congrArg Over.Hom.left (U.matchingCone.w f)

/-- A compatible boundary over a test scheme with structure map `p`. -/
@[ext]
structure Boundary (p : S ⟶ X) where
  /-- The restriction to each smaller simplex. -/
  app {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) : S ⟶ U.obj m hm
  /-- Each restriction lies over the same map to the base. -/
  w : ∀ {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n), app a hm ≫ U.π m hm = p
  /-- The restrictions are compatible. -/
  naturality : ∀ {l m : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (hl : l < n) (hm : m < n),
    app b hm ≫ U.map a hl hm = app (a ≫ b) hl

variable {U} {p : S ⟶ X}

attribute [reassoc (attr := simp)] Boundary.w
attribute [reassoc] Boundary.naturality

/-- The cone induced by a compatible boundary. -/
def Boundary.cone (b : U.Boundary p) :
    Cone (U.matchingDiagram ⋙ Scheme.Etale.forget X) where
  pt := Over.mk p
  π :=
    { app := fun a => Over.homMk (b.app a.opMap a.lt) (b.w a.opMap a.lt)
      naturality := by
        intro i j f
        refine Over.OverMorphism.ext ?_
        refine (Category.id_comp (b.app j.opMap j.lt)).trans ?_
        exact ((b.naturality f.val i.opMap j.lt i.lt).trans
          (congrArg (fun a => b.app a j.lt) f.property)).symm }

/-- The classifying map of a compatible boundary. -/
def Boundary.lift (b : U.Boundary p) : S ⟶ U.matching :=
  (U.matchingIsLimit.lift b.cone).left

@[reassoc (attr := simp)]
theorem Boundary.lift_π (b : U.Boundary p) : b.lift ≫ U.matchingπ = p :=
  Over.w (U.matchingIsLimit.lift b.cone)

@[reassoc (attr := simp)]
theorem Boundary.lift_face (b : U.Boundary p) {m : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) : b.lift ≫ U.face a hm = b.app a hm :=
  congrArg Over.Hom.left (U.matchingIsLimit.fac b.cone (.mk a hm))

/-- Joint detection by the augmentation and all restrictions. The augmentation is
needed when `n = 0`. -/
theorem matching_ext {f g : S ⟶ U.matching} (hp : f ≫ U.matchingπ = g ≫ U.matchingπ)
    (h : ∀ {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n), f ≫ U.face a hm = g ≫ U.face a hm) :
    f = g := by
  let f' : Over.mk (f ≫ U.matchingπ) ⟶ U.matchingCone.pt := Over.homMk f rfl
  let g' : Over.mk (f ≫ U.matchingπ) ⟶ U.matchingCone.pt := Over.homMk g hp.symm
  have e : f' = g' := U.matchingIsLimit.hom_ext (fun i =>
    Over.OverMorphism.ext (h i.opMap i.lt))
  exact congrArg Over.Hom.left e

end EtaleDiagram

end EtaleHomotopy
