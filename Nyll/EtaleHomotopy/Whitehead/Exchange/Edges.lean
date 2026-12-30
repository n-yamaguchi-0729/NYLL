/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Adjacent
public import Nyll.EtaleHomotopy.Whitehead.Exchange.Replacement
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The two adjacent-face identities

Exchanging positive faces leaves the first vertex unchanged. Exchanging
faces zero and one transports the difference backwards along the
initial edge.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity FundamentalGroupoid
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Singular

open Cell

variable {n : ℕ} {Z : TopCat.{u}}

/-- The edge from vertex zero to vertex one. -/
def edge₀₁ (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)

/-- A path across the first edge of the geometric simplex. -/
def firstEdge (n : ℕ) :
    Path (face.{u} (1 : Fin (n + 3)) (initial (n + 1))) (face 0 (initial (n + 1))) where
  toFun t := (coords _).symm (StdSimplex.map (edge₀₁ n)
    (TopCat.stdSimplexHomeomorphI.{u}.symm (TopCat.I.homeomorph.symm t)))
  continuous_toFun := by fun_prop
  source' := by
    change (coords _).symm (StdSimplex.map (edge₀₁ n)
      (TopCat.stdSimplexHomeomorphI.{u}.symm 0)) = _
    rw [TopCat.stdSimplexHomeomorphI_symm_zero, StdSimplex.map_single, face_initial one_ne_zero]
    rfl
  target' := by
    apply (coords _).injective
    change coords _ ((coords _).symm (StdSimplex.map (edge₀₁ n)
      (TopCat.stdSimplexHomeomorphI.{u}.symm 1))) = coords _ (inclusion _ (facet 0 _))
    rw [TopCat.stdSimplexHomeomorphI_symm_one, StdSimplex.map_single,
      Homeomorph.apply_symm_apply, coords_facet, initial, Homeomorph.apply_symm_apply,
      StdSimplex.map_single]
    rfl

theorem realize_firstEdge (u : S Z _⦋n + 2⦌) (t : I) :
    realize u (firstEdge n t) = TopCat.toSSetObj₁Equiv ((S Z).map (edge₀₁ n).op u)
      (TopCat.I.homeomorph.symm t) := by
  change Z.toSSetObjEquiv _ u (coords _ ((coords _).symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

variable [Nontrivial (Fin (n + 1))]

/-- Exchanges of positive faces preserve the difference in the common fiber. -/
theorem exchange_of_ne_zero (u v : S Z _⦋n + 2⦌) (i : Fin (n + 2)) (hi : i ≠ 0)
    (ha : Matching ((S Z).δ i.castSucc u) ((S Z).δ i.castSucc v))
    (hb : Matching ((S Z).δ i.succ u) ((S Z).δ i.succ v))
    (rest : ∀ j, j ≠ i.castSucc → j ≠ i.succ → (S Z).δ j u = (S Z).δ j v)
    (z : Z) (hua : vertex ((S Z).δ i.castSucc u) = z)
    (hva : vertex ((S Z).δ i.castSucc v) = z)
    (hub : vertex ((S Z).δ i.succ u) = z) (hvb : vertex ((S Z).δ i.succ v) = z) :
    difference _ _ ha z hua hva = difference _ _ hb z hub hvb := by
  have h : i.castSucc ≠ 0 := by
    intro e
    exact hi (Fin.castSucc_injective _ (e.trans Fin.castSucc_zero.symm))
  let p := (Path.refl (initial.{u} (n + 2))).cast (face_initial h) (face_initial i.succ_ne_zero)
  have hp (t : I) : Path.refl z t = realize u (p t) := by
    change z = realize u (initial _)
    rw [← face_initial h, ← CategoryTheory.comp_apply, ← realize_face, realize_vertex, hua]
  exact (Difference.act_refl _).symm.trans
    (exchange u v i ha hb rest z z hua hva hub hvb p (Path.refl z) hp)

/-- Exchange of the first two faces requires inverse transport along the
edge joining their initial vertices. -/
theorem exchange_zero (u v : S Z _⦋n + 2⦌)
    (ha : Matching ((S Z).δ 0 u) ((S Z).δ 0 v))
    (hb : Matching ((S Z).δ 1 u) ((S Z).δ 1 v))
    (rest : ∀ j, j ≠ 0 → j ≠ 1 → (S Z).δ j u = (S Z).δ j v)
    (z z' : Z) (hua : vertex ((S Z).δ 0 u) = z) (hva : vertex ((S Z).δ 0 v) = z)
    (hub : vertex ((S Z).δ 1 u) = z') (hvb : vertex ((S Z).δ 1 v) = z')
    (p : Path z' z)
    (hp : ∀ t, p t = TopCat.toSSetObj₁Equiv ((S Z).map (edge₀₁ n).op u)
      (TopCat.I.homeomorph.symm t)) :
    (Higher.localSystem (n + 1) Z).map (fromPath (Path.Homotopic.Quotient.mk p.symm))
      (difference _ _ ha z hua hva) = difference _ _ hb z' hub hvb :=
  exchange u v 0 ha hb rest z z' hua hva hub hvb (firstEdge n).symm p.symm
    (fun t ↦ (hp (σ t)).trans (realize_firstEdge u (σ t)).symm)

end EtaleHomotopy.Singular
