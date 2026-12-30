/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.FinitePower
public import Nyll.EtaleHomotopy.Hypercover.SectionBoundary
public import Nyll.EtaleHomotopy.Hypercover.Special

/-!
# Refining one degree of an étale diagram

Given an étale map to degree `n`, form in degree `m` the fiber product
of all its pullbacks along operators `[n] ⟶ [m]`. A simplex records an
old simplex with a lift of each of its `n`-simplices. Reindexing the
choices defines all face and degeneracy operations simultaneously.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LevelRefinement

variable {X T : Scheme.{u}} (U : EtaleDiagram X allDegrees) {n : ℕ}
  (p : T ⟶ U.obj n trivial)

/-- The family of operators used to lift all `n`-simplices in degree `m`. -/
abbrev operators (m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) : U.obj m trivial ⟶ U.obj n trivial :=
  U.map a trivial trivial

/-- The scheme of simplices together with the lifts of their `n`-simplices. -/
abbrev obj (m : ℕ) := Power.obj (operators U m) p

/-- Forget the lifts. -/
def forget (m : ℕ) : obj U p m ⟶ U.obj m trivial :=
  Power.π (operators U m) p

/-- Evaluate the chosen lift at one operator. -/
def proj {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) : obj U p m ⟶ T :=
  Power.proj (operators U m) p a

@[reassoc]
theorem proj_p {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) :
    proj U p a ≫ p = forget U p m ≫ U.map a trivial trivial :=
  Power.proj_p _ _ a

/-- The old simplex and its lifted simplices determine the new simplex. -/
theorem hom_ext {S : Scheme.{u}} {m : ℕ} {a b : S ⟶ obj U p m}
    (e : a ≫ forget U p m = b ≫ forget U p m)
    (h : ∀ j, a ≫ proj U p j = b ≫ proj U p j) : a = b :=
  Power.hom_ext (operators U m) p e h

variable {k m : ℕ}

/-- Reindex a family of lifts along a simplex operator. -/
def operator (a : ⦋k⦌ ⟶ ⦋m⦌) : obj U p m ⟶ obj U p k :=
  Power.lift (operators U k) p (forget U p m ≫ U.map a trivial trivial)
    (fun j ↦ proj U p (j ≫ a)) (fun j ↦ by
      rw [proj_p, U.map_comp j a trivial trivial trivial, Category.assoc])

@[reassoc]
theorem operator_forget (a : ⦋k⦌ ⟶ ⦋m⦌) :
    operator U p a ≫ forget U p k = forget U p m ≫ U.map a trivial trivial :=
  Power.lift_π _ _ _ _ _

@[reassoc]
theorem operator_proj (a : ⦋k⦌ ⟶ ⦋m⦌) (j : ⦋n⦌ ⟶ ⦋k⦌) :
    operator U p a ≫ proj U p j = proj U p (j ≫ a) :=
  Power.lift_proj _ _ _ _ _ j

variable [Etale p]

/-- Refining a single degree, with its induced simplicial structure. -/
def diagram : EtaleDiagram X allDegrees where
  obj m _ := obj U p m
  π m _ := forget U p m ≫ U.π m trivial
  etale m _ := by
    have : Etale (forget U p m) := inferInstanceAs (Etale (Power.π (operators U m) p))
    infer_instance
  map a _ _ := operator U p a
  map_π a _ _ := by rw [operator_forget_assoc, U.map_π]
  map_id _ _ := by
    apply hom_ext U p
    · rw [operator_forget, U.map_id, Category.id_comp, Category.comp_id]
    intro j
    rw [operator_proj, Category.comp_id, Category.id_comp]
  map_comp a b _ _ _ := by
    apply hom_ext U p
    · rw [operator_forget, U.map_comp _ _ trivial trivial trivial, Category.assoc,
        operator_forget, operator_forget_assoc]
    intro j
    rw [operator_proj, Category.assoc, operator_proj, operator_proj, Category.assoc]

/-- Forget the lifts simplicially. -/
def projection : (diagram U p).Hom U (𝟙 X) where
  app m _ := forget U p m
  w _ _ := (Category.comp_id _).symm
  naturality a _ _ := operator_forget U p a

/-- The projection in the prescribed degree factors through the selected étale map. -/
theorem proj_id_p : proj U p (𝟙 ⦋n⦌) ≫ p = (projection U p).app n trivial := by
  rw [proj_p, U.map_id, Category.comp_id]
  rfl

end EtaleHomotopy.LevelRefinement
