/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Quotient
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Cochains
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exactness of cochains on pointwise split sequences

Splittings can be chosen independently on the simplices of the base.
The absence of a splitting compatible with face maps does not affect
short exactness of the cochain complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Preadditive AlgebraicTopology
open scoped Simplicial

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X : SSet.{u}} {A : Type s} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  {L B Q : LocalSystem X A} (e : L ⟶ B) (p : B ⟶ Q)
  (h : ∀ z, e.hom.app z ≫ p.hom.app z = 0)

/-- The short complex of sections of a fixed dimension. -/
def sectionsSequence (n : SimplexCategory) : ShortComplex A :=
  ShortComplex.mk (change e n) (change p n) (by
    refine Q.sections_ext fun x ↦ ?_
    erw [Category.assoc, change_eval, change_eval_assoc, Category.assoc, h, comp_zero, zero_comp])

variable (split : ∀ z, (ShortComplex.mk _ _ (h z)).Splitting)

/-- Assemble arbitrary fiberwise splittings in this degree. -/
def sectionsSplitting (n : SimplexCategory) : (sectionsSequence e p h n).Splitting where
  r := Limits.Pi.map (fun x : X.obj (op n) ↦ (split (op (X.elementsMk _ x))).r)
  s := Limits.Pi.map (fun x : X.obj (op n) ↦ (split (op (X.elementsMk _ x))).s)
  f_r := by
    refine L.sections_ext fun x ↦ ?_
    erw [Category.assoc, Pi.map_π, change_eval_assoc, Category.assoc, Category.id_comp,
      (split (op (X.elementsMk _ x))).f_r, Category.comp_id]
  s_g := by
    refine Q.sections_ext fun x ↦ ?_
    erw [Category.assoc, change_eval, Pi.map_π_assoc, Category.id_comp,
      (split (op (X.elementsMk _ x))).s_g, Category.comp_id]
    rfl
  id := by
    refine B.sections_ext fun x ↦ ?_
    erw [add_comp, Category.assoc, change_eval, Pi.map_π_assoc, Category.assoc,
      Pi.map_π, change_eval_assoc, Category.assoc, ← comp_add, (split (op (X.elementsMk _ x))).id,
      Category.comp_id, Category.id_comp]
    rfl

/-- A morphism on coefficients acts on the cochain complex. -/
def changeCochains : L.cochains ⟶ B.cochains :=
  (alternatingCofaceMapComplex A).map (changeMap e)

/-- Short complex of cochain complexes attached to the coefficient sequence. -/
def cochainsSequence : ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk (changeCochains e) (changeCochains p) (by
    refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
    exact (sectionsSequence e p h ⦋n⦌).zero)

include split in
/-- The cochain sequence is short exact when it splits on each fiber. -/
theorem shortExact_cochainsSequence :
    (cochainsSequence e p h).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (sectionsSplitting e p h split ⦋n⦌).shortExact

end EtaleHomotopy.LocalSystem
