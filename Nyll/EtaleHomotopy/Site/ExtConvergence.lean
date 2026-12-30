/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExtSpectralSequenceFunctor
public import Nyll.EtaleHomotopy.Site.ConvergenceMap

/-!
# Naturality of the filtered Ext abutment

The morphism of cohomological spectral sequences induced by a change
of coefficients abuts to ordinary postcomposition in Ext.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactTower

open CategoryTheory.Abelian

noncomputable section

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
  (P : ExactTower A) {F G : A}

/-- The usual map in Ext preserves the abutment filtration. -/
theorem extFiltration_map (f : F ⟶ G) (n p : ℕ) {a : Ext.{u} (P.obj 0) F n}
    (ha : a ∈ P.extFiltration F n p) :
    a.comp (Ext.mk₀ f) (add_zero n) ∈ P.extFiltration G n p :=
  (P.extCoupleMap f).couple.targetMap_mem n p ha

/-- The induced map on abutment filtration subgroups. -/
abbrev extFiltrationMap (f : F ⟶ G) (n p : ℕ) :
    P.extFiltration F n p →+ P.extFiltration G n p :=
  (P.extCoupleMap f).couple.filtrationMap n p

/-- The induced map on the graded quotients. -/
abbrev extGradedMap (f : F ⟶ G) (n p : ℕ) : P.extGraded F n p →+ P.extGraded G n p :=
  (P.extCoupleMap f).couple.gradedMap n p

theorem extGradedMap_mk (f : F ⟶ G) (n p : ℕ) (a : P.extFiltration F n p) :
    P.extGradedMap f n p (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (P.extFiltrationMap f n p a) := rfl

/-- The associated graded of the filtered Ext abutment as a functor of coefficients. -/
def extGradedFunctor (n p : ℕ) : A ⥤ Ab.{u} where
  obj F := AddCommGrpCat.of (P.extGraded F n p)
  map f := AddCommGrpCat.ofHom (P.extGradedMap f n p)
  map_id F := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (show P.extGraded F n p from x)
    change P.extGradedMap (𝟙 F) n p (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
    rw [extGradedMap_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (Ext.comp_mk₀_id a.val))
  map_comp {F G H} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (show P.extGraded F n p from x)
    change P.extGradedMap (f ≫ g) n p (QuotientAddGroup.mk a) =
      P.extGradedMap g n p (P.extGradedMap f n p (QuotientAddGroup.mk a))
    rw [extGradedMap_mk, extGradedMap_mk, extGradedMap_mk]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((extFunctorObj (P.obj 0) n).map_comp f g) a.val

/-- The spectral sequence term in the indicated bidegree as a functor of coefficients. -/
abbrev termFunctor (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) : A ⥤ Ab.{u} :=
  P.extSpectralSequenceFunctor ⋙ SpectralSequence.pageFunctor _ _ _ r hr ⋙
    HomologicalComplex.eval _ _ x

/-- Naturality of the convergence isomorphism for an exact tower. -/
def extConvergenceNatIso (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    P.extGradedFunctor (p + q) p ≅ P.termFunctor r (by omega) (p, q) :=
  NatIso.ofComponents (fun F ↦ P.extConvergence F p q r hp hq)
    (fun {F G} f ↦ ((P.extCoupleMap f).couple.comm_convergence
      (P.extCouple F).firstQuadrant (P.extCouple G).firstQuadrant p q r hp hq).symm)

end

end ExactTower

end EtaleHomotopy
