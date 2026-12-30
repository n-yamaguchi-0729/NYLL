/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.TowerComparison
public import Nyll.EtaleHomotopy.Site.ExtSpectralSequenceFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Comparisons of Ext exact couples

An exact functor carrying one resolution to another induces a map
of exact couples by functoriality and associativity of the Yoneda
product. A comparison in the indicated direction suffices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactTower

open CategoryTheory.Abelian

namespace Comparison

noncomputable section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {P : ExactTower A} {Q : ExactTower B} {L : A ⥤ B}
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [HasExt.{u} A] [HasExt.{u} B] (a : P.Comparison Q L)

/-- Transport an Ext class and precompose it with the given comparison. -/
abbrev transport {X : A} {Y : B} (φ : Y ⟶ L.obj X) (F : A) (n : ℕ) :
    Ext.{u} X F n →+ Ext.{u} Y (L.obj F) n :=
  ((Ext.mk₀ φ).precomp _ (zero_add n)).comp (L.mapExtAddHom X F n)

theorem transport_mk₀ {X X' F : A} {Y Y' : B} (φ : Y ⟶ L.obj X) (φ' : Y' ⟶ L.obj X')
    (g : X ⟶ X') (h : Y ⟶ Y') (w : h ≫ φ' = φ ≫ L.map g)
    {n : ℕ} (x : Ext.{u} X' F n) :
    transport φ F n ((Ext.mk₀ g).comp x (zero_add n)) =
      (Ext.mk₀ h).comp (transport φ' F n x) (zero_add n) := by
  change (Ext.mk₀ φ).comp (Ext.mapExactFunctor L _) (zero_add n) =
    (Ext.mk₀ h).comp ((Ext.mk₀ φ').comp (Ext.mapExactFunctor L x) (zero_add n)) (zero_add n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, w]

theorem transport_extClass (F : A) (p n : ℕ) (x : Ext.{u} (P.cycles (p + 1)) F n) :
    transport (a.cycles p) F (n + 1) ((P.shortExact p).extClass.comp x (add_comm 1 n)) =
      (Q.shortExact p).extClass.comp (transport (a.cycles (p + 1)) F n x) (add_comm 1 n) := by
  have he : (Q.shortExact p).extClass.comp (Ext.mk₀ (a.cycles (p + 1))) (add_zero 1) =
      (Ext.mk₀ (a.cycles p)).comp ((P.shortExact p).map_of_exact L).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality (Q.shortExact p)
      ((P.shortExact p).map_of_exact L) (a.sequence p)
  change (Ext.mk₀ (a.cycles p)).comp (Ext.mapExactFunctor L _) (zero_add (n + 1)) =
    (Q.shortExact p).extClass.comp
      ((Ext.mk₀ (a.cycles (p + 1))).comp (Ext.mapExactFunctor L x) (zero_add n)) (add_comm 1 n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 n) (by omega)).symm.trans
    ((congrArg (fun e ↦ Ext.comp e (Ext.mapExactFunctor L x) (add_comm 1 n)) he.symm).trans
      (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega)))

/-- The induced map between the two Ext couples. -/
def couple (F : A) : InitialCouple.Hom (P.extCouple F) (Q.extCouple (L.obj F)) where
  D p n := transport (a.cycles p) F n
  E p n := transport (a.app (p + 1)) F n
  comm_i := a.transport_extClass F
  comm_j p _ x := transport_mk₀ _ _ (P.projection p) (Q.projection p)
    (a.projection_cycles p) x
  comm_k p _ x := transport_mk₀ _ _ (P.inclusion (p + 1)) (Q.inclusion (p + 1))
    (a.cycles_inclusion (p + 1)).symm x

end

end Comparison

end ExactTower

end EtaleHomotopy
