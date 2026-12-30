/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExtCouple
public import Nyll.EtaleHomotopy.Site.Convergence

/-!
# The convergent cohomological spectral sequence of an exact tower

The abutment filtration is defined directly on the target Ext group.
The convergence isomorphism identifies its graded quotients with the
stable values of the spectral sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactTower

open CategoryTheory.Abelian

noncomputable section

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
  (P : ExactTower A) (F : A)

/-- A resolution gives a spectral sequence of contravariant Ext. -/
abbrev extSpectralSequence : CohomologicalSpectralSequence Ab.{u} 1 :=
  (P.extCouple F).couple.spectralSequence

/-- First page identification. -/
theorem extSpectralSequence_firstPage (p q : ℕ) :
    ((P.extSpectralSequence F).page 1).X (p, q) =
      AddCommGrpCat.of (Ext.{u} (P.obj (p + 1)) F q) := rfl

/-- The first page differential is induced by the resolution itself. -/
theorem extSpectralSequence_firstPage_d (p q : ℕ) :
    ((P.extSpectralSequence F).page 1).d (p, q) (p + 1, q) =
      AddCommGrpCat.ofHom ((Ext.mk₀.{u} (P.d (p + 1))).precomp F (zero_add q)) := by
  change (P.extCouple F).couple.page.d _ _ = _
  rw [ExactCouple.page_d _ (InitialCouple.next_one _ _)]
  apply ConcreteCategory.hom_ext
  exact fun a ↦ P.extCouple_d F p q a

/-- The filtration of Ext by images of iterated connecting maps. -/
abbrev extFiltration (n p : ℕ) : AddSubgroup (Ext.{u} (P.obj 0) F n) :=
  (P.extCouple F).couple.filtration n p

/-- The filtration decreases. -/
theorem extFiltration_antitone (n : ℕ) : Antitone (P.extFiltration F n) :=
  (P.extCouple F).couple.filtration_antitone n

/-- The filtration starts at the entire group. -/
theorem extFiltration_zero (n : ℕ) : P.extFiltration F n 0 = ⊤ :=
  (P.extCouple F).couple.filtration_zero n

/-- The filtration is finite in each total degree. -/
theorem extFiltration_eq_bot (n p : ℕ) (h : n < p) : P.extFiltration F n p = ⊥ :=
  (P.extCouple F).firstQuadrant.filtration_eq_bot n p h

/-- Associated graded of the filtered Ext group. -/
abbrev extGraded (n p : ℕ) :=
  P.extFiltration F n p ⧸ (P.extFiltration F n (p + 1)).comap (P.extFiltration F n p).subtype

/-- Convergence, expressed by isomorphisms in the stable range. -/
def extConvergence (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    AddCommGrpCat.of (P.extGraded F (p + q) p) ≅
      ((P.extSpectralSequence F).page r (by omega)).X (p, q) :=
  (P.extCouple F).firstQuadrant.convergence p q r hp hq

end

end ExactTower

end EtaleHomotopy
