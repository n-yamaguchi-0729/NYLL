/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.CotensorLift
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# The simplicial path scheme

For an augmented étale diagram `U` its path scheme in degree `n` represents
maps from `Δ[n] ⊗ Δ[1]` to `U` over the base. The prism is finite and
nonsingular, so the construction uses only finite limits of étale schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open MonoidalCategory

/-- The product of a standard simplex with the interval. -/
abbrev prism (n : ℕ) : SSet.{u} := (Δ[n] : SSet.{u}) ⊗ Δ[1]

namespace Prism

variable {l m n : ℕ}

/-- A simplex of the prism in operator notation. -/
def pair (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) : prism.{u} n _⦋m⦌ :=
  (SSet.stdSimplex.objEquiv.symm b, SSet.stdSimplex.objEquiv.symm a)

/-- The action of a simplicial operator on the first factor of the prism. -/
def map (b : ⦋m⦌ ⟶ ⦋n⦌) : prism.{u} m ⟶ prism n := SSet.stdSimplex.map b ▷ Δ[1]

@[simp]
theorem map_id (n : ℕ) : map.{u} (𝟙 ⦋n⦌) = 𝟙 _ := by
  rw [map, CategoryTheory.Functor.map_id, id_whiskerRight]

theorem map_comp (b : ⦋l⦌ ⟶ ⦋m⦌) (c : ⦋m⦌ ⟶ ⦋n⦌) :
    map.{u} (b ≫ c) = map b ≫ map c := by
  rw [map, Functor.map_comp, comp_whiskerRight]
  rfl

theorem map_pair (c : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) (a : ⦋l⦌ ⟶ ⦋1⦌) :
    (map.{u} c).app (op ⦋l⦌) (pair b a) = pair (b ≫ c) a := rfl

theorem pair_map (c : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) :
    (prism.{u} n).map c.op (pair b a) = pair (c ≫ b) (c ≫ a) := rfl

end Prism

namespace EtaleDiagram

variable {X Y : Scheme.{u}} (U : EtaleDiagram X allDegrees)

/-- The simplicial diagram representing paths in the original diagram. -/
def path : EtaleDiagram X allDegrees where
  obj n _ := U.cotensor (prism n)
  π n _ := U.cotensorπ (prism n)
  etale _ _ := inferInstance
  map {m n} a _ _ := U.cotensorRestrict (prism n) (Prism.map a)
  map_π _ _ _ := cotensorRestrict_π _ _ _
  map_id n _ := by
    apply U.cotensor_ext
    · rw [cotensorRestrict_π, Category.id_comp]
    · intro m x
      rw [cotensorRestrict_eval, Prism.map_id, NatTrans.id_app, types_id_apply, Category.id_comp]
  map_comp a b _ _ _ := by
    apply U.cotensor_ext
    · rw [cotensorRestrict_π, Category.assoc, cotensorRestrict_π, cotensorRestrict_π]
    · intro m x
      rw [cotensorRestrict_eval, Category.assoc, cotensorRestrict_eval, cotensorRestrict_eval,
        Prism.map_comp, NatTrans.comp_app, types_comp_apply]

/-- Evaluation of a path on an interval simplex. -/
def pathEval (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) : U.path.obj n trivial ⟶ U.obj n trivial :=
  U.eval (prism n) (Prism.pair (𝟙 ⦋n⦌) a)

@[reassoc (attr := simp)]
theorem pathEval_π (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    U.pathEval n a ≫ U.π n trivial = U.path.π n trivial := U.eval_π _ _

@[reassoc]
theorem path_map_eval {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) :
    U.path.map b trivial trivial ≫ U.pathEval m a = U.eval (prism n) (Prism.pair b a) := by
  change U.cotensorRestrict (prism n) (Prism.map b) ≫
    U.eval (prism m) (Prism.pair (𝟙 ⦋m⦌) a) = _
  rw [cotensorRestrict_eval, Prism.map_pair, Category.id_comp]

@[reassoc]
theorem path_naturality {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    U.path.map b trivial trivial ≫ U.pathEval m (b ≫ a) =
      U.pathEval n a ≫ U.map b trivial trivial := by
  rw [path_map_eval]
  change _ = U.eval (prism n) (Prism.pair (𝟙 ⦋n⦌) a) ≫ U.map b trivial trivial
  rw [eval_map, Prism.pair_map, Category.comp_id]

/-- Evaluation at either endpoint of a path. -/
def endpoint (e : Fin 2) : U.path.Hom U (𝟙 X) where
  app n _ := U.pathEval n (SimplexCategory.const ⦋n⦌ ⦋1⦌ e)
  w n _ := (U.pathEval_π _ _).trans (Category.comp_id _).symm
  naturality {m n} b _ _ := by
    have h : b ≫ SimplexCategory.const ⦋n⦌ ⦋1⦌ e = SimplexCategory.const ⦋m⦌ ⦋1⦌ e := by
      ext i
      rfl
    exact h ▸ U.path_naturality b (SimplexCategory.const ⦋n⦌ ⦋1⦌ e)

end EtaleDiagram

end EtaleHomotopy
