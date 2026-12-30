/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.RefinedIsomorphism
public import Nyll.EtaleHomotopy.Fibration.PointedHypercover
public import Nyll.EtaleHomotopy.Points.Basic
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Change of refinement at the marked vertex

Pointed maps agree on the chosen geometric lift. The cofiltered category
of étale neighborhoods gives a common restriction on which the vertex
maps agree. Hence the change of coordinates is the identity at the base
vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  {x : P.spec i ⟶ X _⦋0⦌} {U V : PointedHypercover x} (a b : V ⟶ U)

namespace PointedHypercover

/-- Both vertex maps agree after a restriction through the chosen geometric lift. -/
theorem exists_marked_restriction :
    ∃ (W : EtaleOpen X) (g : W ⟶ V.cover.vertexOpen) (y : ConnectedComponents W.left),
      schemeComponents.map g.left y = V.vertex (P.pt i) ∧
      g ≫ ((diagonalOpens X).map a.val).app (op ⦋0⦌) =
        g ≫ ((diagonalOpens X).map b.val).app (op ⦋0⦌) := by
  let Φ := (Scheme.pointSmallEtale x).fiber
  let v : Φ.obj V.cover.vertexOpen.obj := Over.homMk V.lift V.over
  let u : Φ.obj U.cover.vertexOpen.obj := Over.homMk U.lift U.over
  let m (p : V ⟶ U) : Φ.elementsMk _ v ⟶ Φ.elementsMk _ u :=
    Functor.Elements.homMk ((p.val.down.app (op ⦋0⦌)).levels.app (op ⦋0⦌))
      (Over.OverMorphism.ext p.property)
  obtain ⟨W, g, h⟩ := IsCofilteredOrEmpty.cone_maps (m a) (m b)
  let J := levelInclusion X (op ⦋0⦌)
  refine ⟨J.obj W.obj, J.map g.hom, ConnectedComponents.mk (W.val.left (P.pt i)), ?_, ?_⟩
  · exact congrArg (fun w : Φ.obj V.cover.vertexOpen.obj ↦
      ConnectedComponents.mk (w.left (P.pt i))) g.map_val
  · have k : g.hom ≫ (m a).hom = g.hom ≫ (m b).hom := congrArg Functor.Elements.Hom.hom h
    exact ((J.map_comp g.hom (m a).hom).symm.trans (congrArg J.map k)).trans
      (J.map_comp g.hom (m b).hom)

end PointedHypercover

namespace EtaleFrame

variable [LocallyNoetherianLevels X] {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful] {F : (EtaleOpen X)ᵒᵖ ⥤ C} {A : D}
  (e : EtaleFrame F U.cover.vertexOpen (T.obj A))

/-- On the marked fiber, changing pointed lifts to the same stage is the identity. -/
theorem refinedSystemHom_marked :
    (refinedSystemHom T e a.val b.val).hom.app
      (op ((components.obj V.cover.diagonal).elementsMk _ (V.vertex (P.pt i)))) = 𝟙 A := by
  obtain ⟨W, g, y, hy, h⟩ := PointedHypercover.exists_marked_restriction a b
  apply T.map_injective
  let p := ((diagonalOpens X).map a.val).app (op ⦋0⦌)
  let q := ((diagonalOpens X).map b.val).app (op ⦋0⦌)
  let v := V.vertex (P.pt i)
  change T.map (vertexCoordinate V.cover T (e.refineFrame a.val) (e.refineFrame b.val)
    (𝟙 F) v) = T.map (𝟙 A)
  unfold vertexCoordinate
  erw [Functor.map_preimage, T.map_id]
  have h₀ : V.cover.firstVertexMap (op ⦋0⦌) = 𝟙 _ := by
    unfold firstVertexMap
    rw [PrincipalDescent.first_zero]
    exact ((diagonalOpens X).obj V.cover).map_id _
  change e.coordinate e (𝟙 F) (V.cover.firstVertexMap (op ⦋0⦌) ≫ p)
    (V.cover.firstVertexMap (op ⦋0⦌) ≫ q) v = _
  change schemeComponents.map g.left y = v at hy
  rw [h₀, Category.id_comp, Category.id_comp, ← hy, ← e.coordinate_restrict e (𝟙 F) p q g y]
  exact (congrArg (fun t ↦ e.coordinate e (𝟙 F) t (g ≫ q) y) h).trans
    (e.coordinate_id _ _)

end EtaleFrame

end EtaleHomotopy
