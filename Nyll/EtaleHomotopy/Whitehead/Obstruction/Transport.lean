/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.TransportVertex

/-!
# Local coefficients for the obstruction cocycle

The fiber of the coefficient system is the higher homotopy group at
the initial vertex. Along positive cofaces only the identification of
the initial vertices occurs. Along the zeroth coface the path of the
first edge is traversed in reverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SimplexCategory FundamentalGroupoid
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open LocalSystem
open SSet.FundamentalGroupoid (homMk homMk_id)

variable (k : ℕ) (Z : TopCat.{u})

/-- Recover a path class in the space from a path class in its coskeleton. -/
def recoverFunctor : (layer k Z).FundamentalGroupoid ⥤ FundamentalGroupoid Z :=
  SSet.Truncated.mapFundamentalGroupoid (recoverSingular k Z) ⋙ singularFunctor Z

/-- The system of higher homotopy groups on the coskeleton, evaluated at first vertices. -/
def coefficients : LocalSystem (layer k Z) Ab.{u} :=
  ofMonodromy (recoverFunctor k Z ⋙ Higher.localSystem (k + 2) Z)

variable {k Z} {m : ℕ}

private theorem map_fromFirst_const {X : SSet.{u}} (F : X.FundamentalGroupoid ⥤ Ab.{u})
    (x : X _⦋m⦌) (a : ⦋0⦌ ⟶ ⦋m⦌) (ha : a = const _ _ 0)
    {y : X _⦋0⦌} (hy : X.map a.op x = y)
    (e : F.obj (.mk y) = F.obj (.mk (vertexAt x 0))) :
    F.map (inv (homMk (fromFirst a hy))) = eqToHom e := by
  subst a
  subst y
  have h : fromFirst (const _ _ 0) (s := x) rfl = SSet.Edge.id (vertexAt x 0) := by
    apply SSet.Edge.ext
    have t : initialEdge (const ⦋0⦌ ⦋m⦌ 0) = σ 0 ≫ const ⦋0⦌ ⦋m⦌ 0 := Hom.ext_one_left _ _
    change X.map (initialEdge (const ⦋0⦌ ⦋m⦌ 0)).op x =
      X.map (σ 0).op (X.map (const ⦋0⦌ ⦋m⦌ 0).op x)
    rw [t, op_comp, X.map_comp]
    rfl
  erw [h, homMk_id, IsIso.inv_id, F.map_id]
  rfl

variable (x : layer k Z _⦋m + 1⦌)

/-- Every positive face keeps the initial vertex. -/
theorem transport_δ (j : Fin (m + 2)) (hj : j ≠ 0) :
    (coefficients k Z).transport (δ j) (y := x) rfl =
      eqToHom (congrArg (Higher.localGroup (k + 2) Z) (vertex_δ x j hj)) := by
  have h : const ⦋0⦌ ⦋m⦌ 0 ≫ δ j = const _ _ 0 := by
    rw [const_comp]
    exact congrArg (const ⦋0⦌ ⦋m + 1⦌) (Fin.succAbove_of_castSucc_lt _ _
      (Fin.pos_of_ne_zero hj))
  exact map_fromFirst_const (recoverFunctor k Z ⋙ Higher.localSystem (k + 2) Z) x _ h
    (y := vertexAt ((layer k Z).δ j x) 0)
    (by rw [op_comp, Functor.map_comp]; rfl) _

/-- Transport from the zeroth face is inverse transport along the first edge. -/
theorem transport_δ_zero :
    (coefficients k Z).transport (δ 0) (y := x) rfl =
      (Higher.localSystem (k + 2) Z).map
        (fromPath (Path.Homotopic.Quotient.mk (initialPath x).symm)) := by
  let e := firstPath (δ 0) (s := x) rfl
  have h : (recoverFunctor k Z).map (homMk e) =
      fromPath (Path.Homotopic.Quotient.mk (initialPath x)) :=
    (congrArg (singularFunctor Z).map
      (SSet.Truncated.mapFundamentalGroupoid_map_homMk (recoverSingular k Z)
        e.toTruncated)).trans (singularFunctor_homMk (Z := Z) (SSet.Edge.ofTruncated
          (e.toTruncated.map (recoverSingular k Z))))
  apply congrArg ((Higher.localSystem (k + 2) Z).map)
  change (recoverFunctor k Z).map (inv (homMk e)) = _
  exact ((recoverFunctor k Z).map_inv (homMk e)).trans
    ((Groupoid.inv_eq_inv _).symm.trans (congrArg Groupoid.inv h))

end EtaleHomotopy.Whitehead.Obstruction
