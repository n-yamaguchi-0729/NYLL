/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Condition

/-!
# Strict lifts into a mapping path space

A homotopy fixed over a subspace is precisely a map to a space of
paths which are constant over the subspace. This encodes the entire
lifting problem using strict diagrams, suitable for gluing.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u

namespace EtaleHomotopy.CellLift

variable {A B P Q E F : TopCat.{u}}

/-- Lifts from a square over `p` to a strict square over `w`. -/
def Strict (i : A ⟶ B) (p : P ⟶ Q) (w : E ⟶ F) (α : P ⟶ E) (β : Q ⟶ F) : Prop :=
  ∀ (a : A ⟶ P) (b : B ⟶ Q), i ≫ b = a ≫ p →
    ∃ l : B ⟶ E, i ≫ l = a ≫ α ∧ l ≫ w = b ≫ β

variable (w : E ⟶ F)

/-- A path with a specified lift of its endpoint. -/
def Paths : TopCat.{u} := TopCat.of {z : E × C(I, F) // z.2 1 = w z.1}

namespace Paths

/-- The specified lift. -/
def point : Paths w ⟶ E := TopCat.ofHom ⟨fun z ↦ z.val.1, by fun_prop⟩

/-- The path. -/
def track : C(Paths w, C(I, F)) := ⟨fun z ↦ z.val.2, by fun_prop⟩

/-- The initial point downstairs. -/
def start : Paths w ⟶ F := TopCat.ofHom ⟨fun z ↦ z.val.2 0, by fun_prop⟩

/-- The inclusion by constant paths. -/
def constant : E ⟶ Paths w :=
  TopCat.ofHom ⟨fun e ↦ ⟨(e, ContinuousMap.const I (w e)), rfl⟩, by fun_prop⟩

@[reassoc]
theorem constant_start : constant w ≫ start w = w := rfl

@[reassoc]
theorem constant_point : constant w ≫ point w = 𝟙 _ := rfl

end Paths

variable {w} {n : ℕ} {p : P ⟶ Q} {α : P ⟶ E} {β : Q ⟶ F}

/-- Encode the relative lifting condition by strict lifts into the path space. -/
theorem CanLift.strict (H : CanLift n p w α β) :
    Strict (Cell.inclusion n) p (Paths.start w) (α ≫ Paths.constant w) β := by
  intro a b h
  obtain ⟨l, hl, ⟨K⟩⟩ := H a b h
  let G : C(Cell.ambient n, C(I, F)) :=
    ContinuousMap.curry (K.symm.toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap)
  let L : Cell.ambient n ⟶ Paths w := TopCat.ofHom
    ⟨fun x ↦ ⟨(l x, G x), K.symm.apply_one x⟩,
      (l.hom.continuous.prodMk G.continuous).subtype_mk _⟩
  refine ⟨L, ConcreteCategory.hom_ext _ _ fun x ↦ ?_,
    ConcreteCategory.hom_ext _ _ fun x ↦ K.symm.apply_zero x⟩
  apply Subtype.ext
  apply Prod.ext (ConcreteCategory.congr_hom hl x)
  exact ContinuousMap.ext fun t ↦ (K.symm.eq_snd t (Set.mem_range_self x)).trans
    (congrArg w (ConcreteCategory.congr_hom hl x))

end EtaleHomotopy.CellLift
