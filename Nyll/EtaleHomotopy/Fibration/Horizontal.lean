/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.TransitionIso
public import Nyll.EtaleHomotopy.Fibration.FrameComparison

/-!
# Descent of the horizontal transition isomorphism

Pull the chosen vertex trivialization to both ends of each edge.
The commutative square in bidegree (1,1) says precisely that the
horizontal transport, expressed in these trivializations, respects
the vertical changes of frame. It descends to an equivariant
isomorphism over the edge scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Labels RightSpace

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}

@[reassoc]
theorem SimplicialHypercover.face_square (U : SimplicialHypercover X) (i j : Fin 2) :
    U.verticalFace i ≫ U.vertices.δ j =
      U.horizontalFace j ≫ (U.row (op ⦋0⦌)).simplicial.δ i :=
  (U.map (SimplexCategory.δ j).op).naturality (SimplexCategory.δ i) trivial trivial

/-- A principal vertex bundle trivialized over the vertices of a hypercover. -/
structure VertexChart (G : Type u) [Group G] (U : SimplicialHypercover X) where
  /-- The vertex bundle. -/
  P : RightSpace G (X _⦋0⦌)
  /-- The chosen local section. -/
  s : U.vertices _⦋0⦌ ⟶ P.Y
  /-- Right translates of this section trivialize the bundle. -/
  trivializes : P.Trivializes (U.vertexMap.app (op ⦋0⦌)) s

namespace VertexChart

variable (A : VertexChart G U)

theorem principal : A.P.IsPrincipal := ⟨_, _, inferInstanceAs (Etale (U.vertexMap.app (op ⦋0⦌))),
  inferInstanceAs (Surjective (U.vertexMap.app (op ⦋0⦌))), _, A.trivializes⟩

theorem endpoint (i : Fin 2) :
    U.vertexMap.app (op ⦋1⦌) ≫ X.δ i = (U.vertices.δ i ≫ A.s) ≫ A.P.p := by
  rw [Category.assoc, A.trivializes.over, SimplicialObject.δ_naturality]

/-- The section over an endpoint of the universal horizontal edge. -/
def endSection (i : Fin 2) :
    U.vertices _⦋1⦌ ⟶ (A.P.pulled (X.δ i)).Y :=
  A.P.lift (X.δ i) _ _ (A.endpoint i)

@[reassoc]
theorem endSection_over (i : Fin 2) :
    A.endSection i ≫ (A.P.pulled (X.δ i)).p = U.vertexMap.app (op ⦋1⦌) :=
  A.P.lift_over _ _ _ _

@[reassoc]
theorem endSection_down (i : Fin 2) :
    A.endSection i ≫ A.P.down (X.δ i) = U.vertices.δ i ≫ A.s :=
  A.P.lift_down _ _ _ _

theorem endSection_trivializes (i : Fin 2) :
    (A.P.pulled (X.δ i)).Trivializes (U.vertexMap.app (op ⦋1⦌)) (A.endSection i) :=
  A.P.pulled_trivializes _ A.principal _ _ _

/-- The vertical change of trivialization. -/
def HasVertical (v : Labels ((U.row (op ⦋0⦌)).simplicial _⦋1⦌) G) : Prop :=
  A.P.shift ((U.row (op ⦋0⦌)).simplicial.δ 0 ≫ A.s) v =
    (U.row (op ⦋0⦌)).simplicial.δ 1 ≫ A.s

/-- The interchange law in bidegree (1,1). -/
def Square (U : SimplicialHypercover X)
    (v : Labels ((U.row (op ⦋0⦌)).simplicial _⦋1⦌) G) (a : Labels (U.vertices _⦋1⦌) G) : Prop :=
  pull (U.verticalFace 0) a * pull (U.horizontalFace 1) v =
    pull (U.horizontalFace 0) v * pull (U.verticalFace 1) a

variable {v : Labels ((U.row (op ⦋0⦌)).simplicial _⦋1⦌) G}
  {a : Labels (U.vertices _⦋1⦌) G}

theorem endSection_vertical (hv : A.HasVertical v) (i : Fin 2) :
    (A.P.pulled (X.δ i)).shift (U.verticalFace 0 ≫ A.endSection i) (pull (U.horizontalFace i) v) =
      U.verticalFace 1 ≫ A.endSection i := by
  apply pulled_ext
  · rw [shift_over, Category.assoc, Category.assoc, endSection_over]
    exact ((U.row (op ⦋1⦌)).map_π _ _ _).trans ((U.row (op ⦋1⦌)).map_π _ _ _).symm
  · rw [shift_down, Category.assoc, Category.assoc, endSection_down, U.face_square_assoc,
      U.face_square_assoc]
    unfold HasVertical at hv
    erw [Category.assoc, Category.assoc, ← comp_shift, hv]
    rfl

theorem target_vertical (hv : A.HasVertical v) (h : Square U v a) :
    (A.P.pulled (X.δ 0)).shift
        (U.verticalFace 0 ≫ (A.P.pulled (X.δ 0)).shift (A.endSection 0) a)
        (pull (U.horizontalFace 1) v) =
      U.verticalFace 1 ≫ (A.P.pulled (X.δ 0)).shift (A.endSection 0) a := by
  rw [comp_shift, comp_shift, ← shift_mul, h, shift_mul, endSection_vertical A hv]

theorem existsUnique_horizontal (hv : A.HasVertical v) (h : Square U v a) :
    ∃! φ : (A.P.pulled (X.δ 1)).Iso (A.P.pulled (X.δ 0)),
      A.endSection 1 ≫ φ.e.hom = (A.P.pulled (X.δ 0)).shift (A.endSection 0) a :=
  existsUnique_iso_of_edges (U.row (op ⦋1⦌)) (A.endSection_trivializes 1)
    ((A.endSection_trivializes 0).shift a) _ (A.endSection_vertical hv 1) (A.target_vertical hv h)

/-- The descended horizontal transition isomorphism. -/
def horizontal (hv : A.HasVertical v) (h : Square U v a) :
    (A.P.pulled (X.δ 1)).Iso (A.P.pulled (X.δ 0)) :=
  (A.existsUnique_horizontal hv h).exists.choose

theorem rel_horizontal (hv : A.HasVertical v) (h : Square U v a) :
    (FaceTransition.ofIso A.P (A.horizontal hv h)).Rel (U.vertexMap.app (op ⦋1⦌))
      (U.vertices.δ 1 ≫ A.s) (A.P.shift (U.vertices.δ 0 ≫ A.s) a) :=
  FaceTransition.ofIso_rel A.P _ _ _ _ (A.endpoint 1) (A.endpoint 0) _
    (A.existsUnique_horizontal hv h).exists.choose_spec

/-- The vertex bundle and the descended transition form principal descent data. -/
def descent (hv : A.HasVertical v) (h : Square U v a)
    (ha : pull (U.vertices.δ (1 : Fin 3)) a =
      pull (U.vertices.δ 0) a * pull (U.vertices.δ 2) a) : PrincipalDescent G X :=
  FaceTransition.ofFrame U.vertexMap A.s a (A.rel_horizontal hv h) A.principal
    (FaceTransition.ofIso_respectsShift A.P _) ha

end VertexChart

end EtaleHomotopy
