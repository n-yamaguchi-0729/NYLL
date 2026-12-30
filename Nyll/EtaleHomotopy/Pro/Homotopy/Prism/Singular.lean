/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Descend
public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Maps
public import Nyll.EtaleHomotopy.Pro.Homotopy.Family
public import Mathlib.AlgebraicTopology.SingularSet

/-!
# Singular simplices on a simplicial cylinder

Given a simplicial map from a cylinder to a singular set, each simplex
of the base determines a compatible family of singular simplices on a
geometric prism.
-/

@[expose] public section

open CategoryTheory Convexity MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Prism

variable {X : SSet.{u}} {Y : TopCat.{u}} {n m k : ℕ}

/-- The base projection of a simplex in the prism. -/
def base (g : Fin (m + 1) →o Fin (n + 1) × Fin 2) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ (g i).1, fun _ _ h ↦ (g.monotone h).1⟩

/-- The interval projection of a simplex in the prism. -/
def height (g : Fin (m + 1) →o Fin (n + 1) × Fin 2) : ⦋m⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ (g i).2, fun _ _ h ↦ (g.monotone h).2⟩

/-- Restriction of a simplex and the interval to an ordered chain. -/
noncomputable def cylinderSimplex (x : X _⦋n⦌)
    (g : Fin (m + 1) →o Fin (n + 1) × Fin 2) : (X ⊗ Δ[1]) _⦋m⦌ :=
  (X.map (base g).op x, SSet.stdSimplex.objEquiv.symm (height g))

/-- A change of chart by precomposition acts by simplicial restriction. -/
theorem cylinderSimplex_comp (x : X _⦋n⦌) (a : Fin (k + 1) →o Fin (m + 1))
    (g : Fin (m + 1) →o Fin (n + 1) × Fin 2) :
    cylinderSimplex x (g.comp a) =
      (X ⊗ Δ[1]).map (show ⦋k⦌ ⟶ ⦋m⦌ from SimplexCategory.Hom.mk a).op (cylinderSimplex x g) := by
  let b : ⦋k⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk a
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (X.map_comp (base g).op b.op) x
  · rfl

/-- Simplicial restriction of the base agrees with change of base of the chart. -/
theorem cylinderSimplex_baseChange (x : X _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋n⦌)
    (g : Fin (k + 1) →o Fin (m + 1) × Fin 2) :
    cylinderSimplex (X.map a.op x) g =
      cylinderSimplex x (baseChange (SimplexCategory.Hom.toOrderHom a) g) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (X.map_comp a.op (base g).op).symm x
  · rfl

/-- The compatible family associated to a simplicial map out of a cylinder. -/
noncomputable def singularFamily (K : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y) (x : X _⦋n⦌) :
    Family (Fin (n + 1) × Fin 2) Y where
  app {m} g := Y.toSSetObjEquiv (op ⦋m⦌) (K.app _ (cylinderSimplex x g))
  naturality {k m} a g s := by
    let b : ⦋k⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk a
    have h := K.naturality_apply b.op (cylinderSimplex x g)
    rw [cylinderSimplex_comp]
    exact congrArg (fun y ↦ Y.toSSetObjEquiv (op ⦋k⦌) y s) h

end EtaleHomotopy.Prism
