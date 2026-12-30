/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.TransportTriangle
public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.LocalSystem
public import Nyll.EtaleHomotopy.Pro.LocalSystem.FirstVertex

/-!
# From singular edges to the topological fundamental groupoid

The functor sends each singular edge to its parametrized path. A
singular triangle supplies the homotopy certifying composition.
-/

@[expose] public section

noncomputable section

open CategoryTheory FundamentalGroupoid
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {Z : TopCat.{u}} {a b c : S Z _⦋0⦌}

/-- An edge in the singular complex read as an ordinary path. -/
def singularPath (e : (S Z).Edge a b) :
    Path (TopCat.toSSetObj₀Equiv a) (TopCat.toSSetObj₀Equiv b) :=
  TopCat.pathEquiv {
    hom := TopCat.toSSetObj₁Equiv e.edge
    hom₀ := (TopCat.toSSetObj₁Equiv_apply_zero _).trans
      (congrArg TopCat.toSSetObj₀Equiv e.src_eq)
    hom₁ := (TopCat.toSSetObj₁Equiv_apply_one _).trans
      (congrArg TopCat.toSSetObj₀Equiv e.tgt_eq) }

private theorem singularPath_side (e : (S Z).Edge a b) (x : S Z _⦋2⦌)
    (j : Fin 3) (h : (S Z).δ j x = e.edge) (t : I) :
    singularPath e t = Z.toSSetObjEquiv _ x (triangleSide j t) := by
  change TopCat.toSSetObj₁Equiv e.edge (TopCat.I.homeomorph.symm t) = _
  rw [← h]
  exact TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.δ j) x
    (Convexity.StdSimplex.homeomorphI.symm t)

theorem singularPath_comp {p : (S Z).Edge a b} {q : (S Z).Edge b c} {r : (S Z).Edge a c}
    (h : p.CompStruct q r) :
    fromPath (Path.Homotopic.Quotient.mk (singularPath p)) ≫
      fromPath (Path.Homotopic.Quotient.mk (singularPath q)) =
    fromPath (Path.Homotopic.Quotient.mk (singularPath r)) :=
  (fromPath_eq_iff_homotopic ((singularPath p).trans (singularPath q)) (singularPath r)).mpr
    (triangleSide_comp (Z := Z) (Z.toSSetObjEquiv _ h.simplex) _ _ _
      (singularPath_side p h.simplex 2 h.d₂) (singularPath_side q h.simplex 0 h.d₀)
      (singularPath_side r h.simplex 1 h.d₁))

/-- Geometric interpretation of the fundamental groupoid of the singular complex. -/
def singularFunctor (Z : TopCat.{u}) : (S Z).FundamentalGroupoid ⥤ FundamentalGroupoid Z :=
  SSet.FundamentalGroupoid.desc (fun a ↦ .mk (TopCat.toSSetObj₀Equiv a))
    (fun e ↦ fromPath (Path.Homotopic.Quotient.mk (singularPath e)))
    (fun h ↦ singularPath_comp h)

theorem singularFunctor_homMk (e : (S Z).Edge a b) :
    (singularFunctor Z).map (SSet.FundamentalGroupoid.homMk e) =
      fromPath (Path.Homotopic.Quotient.mk (singularPath e)) :=
  SSet.FundamentalGroupoid.desc_map_homMk _ _ _ _

end EtaleHomotopy.Whitehead.Obstruction
