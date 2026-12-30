/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Prism

/-!
# Evaluation of path schemes on test objects

The simplicial set of sections of the path scheme carries an evaluation
map from its product with the interval. The classifying map for a prism
agrees with prescribed paths on any subcomplex on which the prism agrees
with this evaluation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open MonoidalCategory

namespace EtaleDiagram

variable {X S : Scheme.{u}} (U : EtaleDiagram X allDegrees)
  {K : SSet.{u}} (p : S ⟶ X)

/-- Evaluate a family of paths to obtain a map on a simplicial cylinder. -/
def uncurryPath (g : K ⟶ U.path.sections p) : K ⊗ Δ[1] ⟶ U.sections p where
  app m := TypeCat.ofHom fun x =>
    ⟨(g.app m x.1).val ≫ U.pathEval m.unop.len (SSet.stdSimplex.objEquiv x.2),
      by rw [Category.assoc, pathEval_π]; exact (g.app m x.1).property⟩
  naturality m l d := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    let a := SSet.stdSimplex.objEquiv x.2
    change (g.app l (K.map d x.1)).val ≫ U.pathEval l.unop.len (d.unop ≫ a) =
      ((g.app m x.1).val ≫ U.pathEval m.unop.len a) ≫ U.map d.unop trivial trivial
    refine (congrArg (· ≫ U.pathEval l.unop.len (d.unop ≫ a))
      (section_naturality p g d.unop x.1).symm).trans ?_
    rw [Category.assoc, path_naturality, Category.assoc]

variable {n : ℕ}

/-- Joint detection by the base and evaluations on all intervals in all degrees. -/
theorem path_ext {r s : S ⟶ U.path.obj n trivial}
    (e : r ≫ U.path.π n trivial = s ≫ U.path.π n trivial)
    (h : ∀ (m : ℕ) (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌),
      r ≫ U.path.map b trivial trivial ≫ U.pathEval m a =
        s ≫ U.path.map b trivial trivial ≫ U.pathEval m a) : r = s := by
  apply U.cotensor_ext (prism n) e
  intro m z
  have eq := h m (SSet.stdSimplex.objEquiv z.1) (SSet.stdSimplex.objEquiv z.2)
  rw [path_map_eval] at eq
  exact eq

/-- A map from an entire prism gives a path simplex over the test object. -/
def pathLift (t : prism n ⟶ U.sections p) : S ⟶ U.path.obj n trivial :=
  cotensorLift p t

@[reassoc (attr := simp)]
theorem pathLift_π (t : prism n ⟶ U.sections p) :
    U.pathLift p t ≫ U.path.π n trivial = p := cotensorLift_π p t

@[reassoc]
theorem pathLift_eval (t : prism n ⟶ U.sections p) {m : ℕ}
    (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) :
    U.pathLift p t ≫ U.path.map b trivial trivial ≫ U.pathEval m a =
      (t.app (op ⦋m⦌) (Prism.pair b a)).val := by
  rw [path_map_eval]
  exact cotensorLift_eval p t _

/-- Evaluation at an endpoint is the corresponding simplex of the prism. -/
theorem pathLift_endpoint (t : prism n ⟶ U.sections p) (e : Fin 2) (y : U.sections p _⦋n⦌)
    (h : Prism.endMap Δ[n] e ≫ t = SSet.yonedaEquiv.symm y) :
    U.pathLift p t ≫ (U.endpoint e).app n trivial = y.val := by
  let x : Δ[n] _⦋n⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x
  change t.app _ (Prism.pair (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋1⦌ e)) =
    (SSet.yonedaEquiv.symm y).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) at he
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id,
    types_id_apply] at he
  exact (cotensorLift_eval p t _).trans (congrArg (fun z : U.sections p _⦋n⦌ => z.val) he)

/-- Agreement of maps on a cylinder gives agreement of the classified paths. -/
theorem pathLift_restrict (t : prism n ⟶ U.sections p) (j : K ⟶ Δ[n])
    (g : K ⟶ U.path.sections p) (h : j ▷ Δ[1] ≫ t = U.uncurryPath p g)
    {m : ℕ} (x : K _⦋m⦌) :
    U.pathLift p t ≫ U.path.map (SSet.stdSimplex.objEquiv (j.app _ x)) trivial trivial =
      (g.app (op ⦋m⦌) x).val := by
  apply U.path_ext
  · rw [Category.assoc, map_π, pathLift_π]
    exact (g.app _ x).property.symm
  intro l b a
  rw [Category.assoc, ← reassoc_of% (U.path.map_comp b _ trivial trivial trivial),
    pathLift_eval, section_naturality_assoc p g]
  let z : (K ⊗ Δ[1]) _⦋l⦌ := (K.map b.op x, SSet.stdSimplex.objEquiv.symm a)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋l⦌)) z
  have he' := congrArg (fun s : U.sections p _⦋l⦌ => s.val) he
  change (t.app (op ⦋l⦌) (j.app (op ⦋l⦌) (K.map b.op x),
      SSet.stdSimplex.objEquiv.symm a)).val =
    (g.app (op ⦋l⦌) (K.map b.op x)).val ≫ U.pathEval l a at he'
  have hj := ConcreteCategory.congr_hom (j.naturality b.op) x
  rw [types_comp_apply, types_comp_apply] at hj
  rw [hj] at he'
  exact he'

end EtaleDiagram

end EtaleHomotopy
