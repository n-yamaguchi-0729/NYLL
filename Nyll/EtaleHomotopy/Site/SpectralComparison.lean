/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExtComparison
public import Nyll.EtaleHomotopy.Site.ExtConvergence

/-!
# Comparison maps on Ext spectral sequences

A comparison induces a natural transformation of spectral sequence
functors. The map on abutments is the ordinary transport map in Ext
and is compatible with the isomorphisms in the stable range.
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

theorem transport_naturality {X F G : A} {Y : B} (φ : Y ⟶ L.obj X)
    (f : F ⟶ G) (n : ℕ) (x : Ext.{u} X F n) :
    transport φ G n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (transport φ F n x).comp (Ext.mk₀ (L.map f)) (add_zero n) := by
  change (Ext.mk₀ φ).comp (Ext.mapExactFunctor L _) (zero_add n) =
    ((Ext.mk₀ φ).comp (Ext.mapExactFunctor L x) (zero_add n)).comp _ (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)).symm

/-- The natural transformation of spectral sequences induced by a tower comparison. -/
def spectralMap : P.extSpectralSequenceFunctor ⟶ L ⋙ Q.extSpectralSequenceFunctor where
  app F := (a.couple F).couple.spectralMap
  naturality {F G} f := by
    apply (P.extCouple F).firstQuadrant.hom_ext
    intro p q
    apply ConcreteCategory.hom_ext
    exact transport_naturality (a.app (p + 1)) f q

/-- The map of first pages transports Ext classes of each resolution term. -/
theorem spectralMap_one (F : A) (p q : ℕ) :
    (((a.spectralMap.app F).hom 1).f (p, q)) =
      AddCommGrpCat.ofHom (transport (a.app (p + 1)) F q) := rfl

/-- The map of abutments transports Ext from the augmented object. -/
theorem transport_mem (F : A) (n p : ℕ) {x : Ext.{u} (P.obj 0) F n}
    (hx : x ∈ P.extFiltration F n p) :
    transport (a.app 0) F n x ∈ Q.extFiltration (L.obj F) n p :=
  (a.couple F).couple.targetMap_mem n p hx

/-- The comparison map induced on the graded pieces. -/
def gradedMap (n p : ℕ) : P.extGradedFunctor n p ⟶ L ⋙ Q.extGradedFunctor n p where
  app F := AddCommGrpCat.ofHom ((a.couple F).couple.gradedMap n p)
  naturality {F G} f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective (show P.extGraded F n p from x)
    exact congrArg (QuotientAddGroup.mk (s := (Q.extFiltration (L.obj G) n (p + 1)).comap
      (Q.extFiltration (L.obj G) n p).subtype))
      (Subtype.ext (transport_naturality (a.app 0) f n b.val))

/-- Compatibility of the comparison with the natural convergence isomorphism. -/
theorem convergence (F : A) (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (P.extConvergence F p q r hp hq).hom ≫ ((a.spectralMap.app F).hom r (by omega)).f (p, q) =
      (a.gradedMap (p + q) p).app F ≫ (Q.extConvergence (L.obj F) p q r hp hq).hom :=
  (a.couple F).couple.comm_convergence (P.extCouple F).firstQuadrant
    (Q.extCouple (L.obj F)).firstQuadrant p q r hp hq

end

end Comparison

end ExactTower

end EtaleHomotopy
