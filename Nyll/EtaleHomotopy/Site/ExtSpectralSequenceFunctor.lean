/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.InitialHom
public import Nyll.EtaleHomotopy.Site.SpectralSequenceMap
public import Nyll.EtaleHomotopy.Site.ExtSpectralSequence

/-!
# Functoriality of the Ext spectral sequence

Postcomposition with a coefficient morphism commutes with all the
connecting maps by associativity of the Yoneda product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

noncomputable section

/-- For first-quadrant sources, equality on the nonnegative bidegrees of
the first page suffices for equality of spectral sequence morphisms. -/
theorem ExactCouple.FirstQuadrant.hom_ext {C C' : ExactCouple.{u} 1}
    (h : C.FirstQuadrant) {f g : C.spectralSequence ⟶ C'.spectralSequence}
    (he : ∀ p q : ℕ, (f.hom 1).f (p, q) = (g.hom 1).f (p, q)) : f = g := by
  apply spectralSequence_hom_ext
  apply HomologicalComplex.hom_ext
  intro x
  by_cases hx : x.1 < 0 ∨ x.2 < 0
  · exact (h.isZero 1 (by omega) x hx).eq_of_src _ _
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℕ, x = ((p : ℤ), (q : ℤ)) :=
    ⟨x.1.toNat, x.2.toNat, Prod.ext (Int.toNat_of_nonneg (by omega)).symm
      (Int.toNat_of_nonneg (by omega)).symm⟩
  exact he p q

namespace ExactTower

open CategoryTheory.Abelian

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
  (P : ExactTower A) {F G : A}

/-- Map of exact couples induced by postcomposition. -/
def extCoupleMap (f : F ⟶ G) : InitialCouple.Hom (P.extCouple F) (P.extCouple G) where
  D p q := (Ext.mk₀ f).postcomp (P.cycles p) (add_zero q)
  E p q := (Ext.mk₀ f).postcomp (P.obj (p + 1)) (add_zero q)
  comm_i p q a :=
    Ext.comp_assoc (P.shortExact p).extClass a (Ext.mk₀ f) (add_comm 1 q)
      (add_zero q) (by omega)
  comm_j p q a :=
    Ext.comp_assoc (Ext.mk₀ (P.projection p)) a (Ext.mk₀ f) (zero_add q)
      (add_zero q) (by omega)
  comm_k p q a :=
    Ext.comp_assoc (Ext.mk₀ (P.inclusion (p + 1))) a (Ext.mk₀ f) (zero_add q)
      (add_zero q) (by omega)

/-- Functor from coefficients to convergent cohomological spectral sequences. -/
def extSpectralSequenceFunctor : A ⥤ CohomologicalSpectralSequence Ab.{u} 1 where
  obj := P.extSpectralSequence
  map f := (P.extCoupleMap f).couple.spectralMap
  map_id F := by
    apply (P.extCouple F).firstQuadrant.hom_ext
    intro p q
    exact (extFunctorObj (P.obj (p + 1)) q).map_id F
  map_comp {F G H} f g := by
    apply (P.extCouple F).firstQuadrant.hom_ext
    intro p q
    exact (extFunctorObj (P.obj (p + 1)) q).map_comp f g

/-- The map of first pages is postcomposition in Ext. -/
theorem extSpectralSequenceFunctor_map_one (f : F ⟶ G) (p q : ℕ) :
    (((P.extSpectralSequenceFunctor).map f).hom 1).f (p, q) =
      (extFunctorObj (P.obj (p + 1)) q).map f := rfl

end ExactTower

end

end EtaleHomotopy
