/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.GradedCouple
public import Nyll.EtaleHomotopy.Site.ExactTower
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# The Ext exact couple of a resolution

Applying Ext contravariantly in the resolution variable constructs
an exact couple. At its lower edge the injectivity condition follows
from epimorphicity of the projection onto cycles.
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

/-- The first quadrant exact couple associated to the Ext long exact sequences. -/
def extCouple : InitialCouple.{u} where
  D p q := AddCommGrpCat.of (Ext.{u} (P.cycles p) F q)
  E p q := AddCommGrpCat.of (Ext.{u} (P.obj (p + 1)) F q)
  i p q := (P.shortExact p).extClass.precomp F (add_comm 1 q)
  j p q := (Ext.mk₀ (P.projection p)).precomp F (zero_add q)
  k p q := (Ext.mk₀ (P.inclusion (p + 1))).precomp F (zero_add q)
  ij p q := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.contravariant_sequence_exact₃' (P.shortExact p) F q _ (add_comm 1 q))
  j_zero p := Ext.precomp_mk₀_injective_of_epi F (P.projection p)
  jk p q := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.contravariant_sequence_exact₂' (P.shortExact p) F q)
  ki p q := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.contravariant_sequence_exact₁' (P.shortExact p) F q _ (add_comm 1 q))

/-- The first differential is precomposition with the original differential. -/
theorem extCouple_d (p q : ℕ) (a : Ext.{u} (P.obj (p + 1)) F q) :
    (P.extCouple F).j (p + 1) q ((P.extCouple F).k p q a) =
      (Ext.mk₀ (P.d (p + 1))).comp a (zero_add q) := by
  change (Ext.mk₀ (P.projection (p + 1))).comp
    ((Ext.mk₀ (P.inclusion (p + 1))).comp a (zero_add q)) (zero_add q) = _
  rw [Ext.mk₀_comp_mk₀_assoc, P.projection_inclusion]

end

end ExactTower

end EtaleHomotopy
