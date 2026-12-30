/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Realization
public import Nyll.EtaleHomotopy.Pro.Simplicial.Components

/-!
# Singular simplices as maps from realized cells

The face maps of the singular complex become precomposition by the
realized cofaces. In particular equality on simplicial faces is
equivalent to agreement on the realized boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Singular

open Cell

/-- The singular simplicial set of a space. -/
abbrev S (Z : TopCat.{u}) : SSet.{u} := TopCat.toSSet.obj Z

variable {n : ℕ} {Z : TopCat.{u}}

/-- The point of the space at the initial vertex. -/
def vertex (x : S Z _⦋n⦌) : Z := TopCat.toSSetObj₀Equiv (vertexAt x 0)

/-- The initial vertex of a realized simplex. -/
def initial (n : ℕ) : ambient.{u} n := (coords n).symm (StdSimplex.single 0)

/-- A coface inclusion between realized cells. -/
abbrev face (i : Fin (n + 2)) : ambient.{u} n ⟶ ambient (n + 1) :=
  facet i ≫ inclusion (n + 1)

/-- A singular simplex interpreted as a map on a realized cell. -/
def realize (x : S Z _⦋n⦌) : ambient n ⟶ Z :=
  TopCat.ofHom ((Z.toSSetObjEquiv _ x).comp (coords n).toContinuousMap)

/-- A map on the realized cell gives a singular simplex. -/
def simplex (g : ambient n ⟶ Z) : S Z _⦋n⦌ :=
  (Z.toSSetObjEquiv _).symm (g.hom.comp (coords n).symm.toContinuousMap)

theorem realize_simplex (g : ambient n ⟶ Z) : realize (simplex g) = g := by
  apply ConcreteCategory.hom_ext
  intro a
  change Z.toSSetObjEquiv _ (simplex g) (coords n a) = g a
  rw [simplex, Equiv.apply_symm_apply]
  exact congrArg g ((coords n).symm_apply_apply a)

theorem simplex_realize (x : S Z _⦋n⦌) : simplex (realize x) = x := by
  apply (Z.toSSetObjEquiv _).injective
  rw [simplex, Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun t ↦ congrArg (Z.toSSetObjEquiv _ x) ((coords n).apply_symm_apply t)

theorem realize_injective : Function.Injective (realize (n := n) (Z := Z)) :=
  Function.LeftInverse.injective simplex_realize

theorem realize_vertex (x : S Z _⦋n⦌) : realize x (initial n) = vertex x := by
  change Z.toSSetObjEquiv _ x (coords n (initial n)) =
    Z.toSSetObjEquiv _ ((S Z).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) default
  rw [initial, Homeomorph.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply,
    Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (StdSimplex.single 0),
    StdSimplex.map_single]
  rfl

theorem realize_face (x : S Z _⦋n + 1⦌) (i : Fin (n + 2)) :
    realize ((S Z).δ i x) = face i ≫ realize x := by
  refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  change Z.toSSetObjEquiv _ ((S Z).δ i x) (coords n t) =
    Z.toSSetObjEquiv _ x (coords _ (inclusion _ (facet i t)))
  rw [TopCat.toSSetObjEquiv_δ_apply, coords_facet]

/-- Two simplices with matching boundary. -/
def Matching (x y : S Z _⦋n + 1⦌) : Prop := ∀ i, (S Z).δ i x = (S Z).δ i y

variable {x y v : S Z _⦋n + 1⦌}

theorem Matching.symm (e : Matching x y) : Matching y x := fun i ↦ (e i).symm

theorem Matching.trans (e : Matching x y) (f : Matching y v) : Matching x v :=
  fun i ↦ (e i).trans (f i)

theorem Matching.boundary (e : Matching x y) :
    inclusion (n + 1) ≫ realize x = inclusion (n + 1) ≫ realize y := by
  refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  obtain ⟨i, b, rfl⟩ := exists_facet a
  have h := congrArg realize (e i)
  rw [realize_face, realize_face] at h
  exact ConcreteCategory.congr_hom h b

theorem matching_of_boundary (e : inclusion (n + 1) ≫ realize x = inclusion (n + 1) ≫
    realize y) : Matching x y := by
  intro j
  apply realize_injective
  rw [realize_face, realize_face, face, Category.assoc, Category.assoc, e]

end EtaleHomotopy.Singular
