/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.BaseChange
public import Nyll.EtaleHomotopy.Fibration.Pointed

/-!
# Cartesian morphisms of pointed fibrations

Cartesian morphisms preserving a marked lift compose, and their
sources are unique up to pointed isomorphism. This gives the unit
and composition laws for base change of pointed isomorphism classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedFibration

variable {G : Type u} [Group G] {X Y Z : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {z : T ⟶ Z _⦋0⦌}

/-- An equivariant cartesian morphism between principal fibrations with marked lifts. -/
structure Cartesian (P : PointedFibration G x) (Q : PointedFibration G y) (f : X ⟶ Y) where
  /-- The map of total spaces. -/
  map : P.Y ⟶ Q.Y
  /-- The structure square is a pullback. -/
  square : IsPullback P.p map f Q.p
  /-- Compatibility with every group element. -/
  equivariant : ∀ g, P.act g ≫ map = map ≫ Q.act g
  /-- The marked lifts correspond. -/
  point : P.point ≫ map.app (op ⦋0⦌) = Q.point

namespace Cartesian

variable {P P' : PointedFibration G x} {Q : PointedFibration G y}
  {R : PointedFibration G z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The identity cartesian morphism. -/
def id (P : PointedFibration G x) : P.Cartesian P (𝟙 X) where
  map := 𝟙 _
  square := IsPullback.id_vert _
  equivariant _ := (Category.comp_id _).trans (Category.id_comp _).symm
  point := Category.comp_id _

/-- Composition of cartesian morphisms. -/
def comp (a : P.Cartesian Q f) (b : Q.Cartesian R g) : P.Cartesian R (f ≫ g) where
  map := a.map ≫ b.map
  square := a.square.paste_vert b.square
  equivariant i := by
    rw [← Category.assoc, a.equivariant, Category.assoc, b.equivariant, Category.assoc]
  point := by rw [NatTrans.comp_app, ← Category.assoc, a.point, b.point]

/-- Base change is unique up to pointed isomorphism. -/
theorem isomorphic (a : P.Cartesian Q f) (b : P'.Cartesian Q f) : P.Isomorphic P' := by
  let e := a.square.isoIsPullback _ _ b.square
  have he : e.hom ≫ P'.p = P.p := a.square.isoIsPullback_hom_fst _ _ b.square
  have hm : e.hom ≫ b.map = a.map := a.square.isoIsPullback_hom_snd _ _ b.square
  refine ⟨⟨e, he, ?_⟩, ?_⟩
  · intro g
    apply b.square.hom_ext
    · rw [Category.assoc, he, P.over, Category.assoc, P'.over, he]
    · rw [Category.assoc, hm, a.equivariant, Category.assoc, b.equivariant, ← Category.assoc, hm]
  · change P.point ≫ e.hom.app (op ⦋0⦌) = P'.point
    apply (b.square.app (op ⦋0⦌)).hom_ext
    · rw [Category.assoc, ← NatTrans.comp_app, he, P.over_point, P'.over_point]
    · rw [Category.assoc, ← NatTrans.comp_app, hm, a.point, b.point]

end Cartesian

variable (P : PointedFibration G y) (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y)

/-- Pull back the fibration and the marked lift. -/
def pullback : PointedFibration G x where
  toPrincipalFibration := P.baseChange f
  point := (P.level (op ⦋0⦌)).lift (f.app (op ⦋0⦌)) x P.point (h.trans P.over_point.symm)
  over_point := (P.level (op ⦋0⦌)).lift_over _ _ _ _

/-- The pullback projection is a pointed cartesian morphism. -/
def cartesianProjection : (P.pullback f h).Cartesian P f where
  map := P.projection f
  square := IsPullback.of_forall_isPullback_app (P.projection_cartesian f)
  equivariant := P.projection_equivariant f
  point := (P.level (op ⦋0⦌)).lift_down _ _ _ _

theorem pullback_id :
    (P.pullback (𝟙 Y) (x := y) (Category.comp_id _)).Isomorphic P :=
  (P.cartesianProjection _ _).isomorphic (Cartesian.id P)

theorem pullback_comp {w : T ⟶ Z _⦋0⦌} (g : Z ⟶ X) (k : w ≫ g.app (op ⦋0⦌) = x)
    (l : w ≫ (g ≫ f).app (op ⦋0⦌) = y) :
    ((P.pullback f h).pullback g k).Isomorphic (P.pullback (g ≫ f) l) :=
  (((P.pullback f h).cartesianProjection g k).comp (P.cartesianProjection f h)).isomorphic
    (P.cartesianProjection _ _)

variable {P} {Q : PointedFibration G y}

theorem Isomorphic.pullback (e : P.Isomorphic Q) :
    (P.pullback f h).Isomorphic (Q.pullback f h) := by
  obtain ⟨φ, hφ⟩ := e
  have sq : IsPullback P.p φ.e.hom (𝟙 Y) Q.p :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans φ.over.symm⟩
  let a : P.Cartesian Q (𝟙 Y) := ⟨φ.e.hom, sq, φ.equivariant, hφ⟩
  have b : (P.pullback f h).Cartesian Q f := by
    have b := (P.cartesianProjection f h).comp a
    rwa [Category.comp_id] at b
  exact b.isomorphic (Q.cartesianProjection f h)

end EtaleHomotopy.PointedFibration
