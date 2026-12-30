/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Comparison of pushouts of chain complexes

A map of pushout squares along monomorphisms induces a quasi-isomorphism
at the fourth corner if it does so at the first three. This follows from
the long exact homology sequences of the two pushouts.
-/

@[expose] public section

open CategoryTheory Limits Preadditive HomologicalComplex

universe v s

namespace EtaleHomotopy.Excision

variable {C : Type s} [Category.{v} C] [Abelian C]

private theorem isIso_map_biprod {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B')
    [IsIso (F.map f)] [IsIso (F.map g)] : IsIso (F.map (biprod.map f g)) := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  have e : F.map (biprod.map f g) ≫ (F.mapBiprod A' B').hom =
      (F.mapBiprod A B).hom ≫ biprod.map (F.map f) (F.map g) := by
    rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, ← F.map_comp, biprod.map_fst, F.map_comp,
        Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
    · rw [Category.assoc, biprod.lift_snd, ← F.map_comp, biprod.map_snd, F.map_comp,
        Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
  have : IsIso (F.map (biprod.map f g) ≫ (F.mapBiprod A' B').hom) := by
    rw [e]
    exact ((F.mapBiprod A B) ≪≫ biprod.mapIso (asIso (F.map f)) (asIso (F.map g))).isIso_hom
  exact IsIso.of_isIso_comp_right _ (F.mapBiprod A' B').hom

variable {A B D P A' B' D' P' : ChainComplex C ℕ}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {t' : A' ⟶ B'} {l' : A' ⟶ D'} {r' : B' ⟶ P'} {b' : D' ⟶ P'}

/-- Homology commutes with finite biproducts, so the direct sum of two
quasi-isomorphisms is again a quasi-isomorphism. -/
theorem quasiIso_biprod (f : A ⟶ A') (g : B ⟶ B') (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso (biprod.map f g) := by
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  let F := homologyFunctor C (ComplexShape.down ℕ) n
  have : IsIso (F.map f) := (quasiIsoAt_iff_isIso_homologyMap f n).mp (hf.quasiIsoAt n)
  have : IsIso (F.map g) := (quasiIsoAt_iff_isIso_homologyMap g n).mp (hg.quasiIsoAt n)
  exact isIso_map_biprod F f g

private theorem shortExact_of_pushout [Mono t] (sq : IsPushout t l r b) :
    sq.shortComplex.ShortExact where
  exact := sq.exact_shortComplex
  mono_f := mono_of_mono_fac (biprod.lift_fst t (-l))
  epi_g := sq.epi_shortComplex_g

variable [Mono t] [Mono t']

/-- Quasi-isomorphisms on three corners of a map of pushout squares along
monomorphisms induce a quasi-isomorphism at the remaining corner. -/
theorem quasiIso_pushout (sq : IsPushout t l r b) (sq' : IsPushout t' l' r' b')
    (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : P ⟶ P')
    (ht : f ≫ t' = t ≫ g) (hl : f ≫ l' = l ≫ h)
    (hr : g ≫ r' = r ≫ k) (hb : h ≫ b' = b ≫ k)
    (hf : QuasiIso f) (hg : QuasiIso g) (hh : QuasiIso h) :
    QuasiIso k := by
  have e₁ : f ≫ biprod.lift t' (-l') = biprod.lift t (-l) ≫ biprod.map g h := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        ht]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc,
        comp_neg, neg_comp, hl]
  have e₂ : biprod.map g h ≫ biprod.desc r' b' = biprod.desc r b ≫ k := by
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, hr]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, hb]
  let φ : sq.shortComplex ⟶ sq'.shortComplex := ShortComplex.homMk f (biprod.map g h) k e₁ e₂
  exact HomologySequence.quasiIso_τ₃ φ (shortExact_of_pushout sq) (shortExact_of_pushout sq')
    hf (quasiIso_biprod g h hg hh)

/-- For a square of chains, excision means that the map from the pushout
of the first three corners is a quasi-isomorphism. -/
def Excisive (sq : CommSq t l r b) : Prop :=
  QuasiIso (pushout.desc r b sq.w)

/-- To verify an excision square one may replace its first three corners
by quasi-isomorphic complexes whose pushout is known. -/
theorem quasiIso_iff_excisive (sq : IsPushout t l r b) (sq' : CommSq t' l' r' b')
    (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : P ⟶ P')
    (ht : f ≫ t' = t ≫ g) (hl : f ≫ l' = l ≫ h)
    (hr : g ≫ r' = r ≫ k) (hb : h ≫ b' = b ≫ k)
    (hf : QuasiIso f) (hg : QuasiIso g) (hh : QuasiIso h) :
    QuasiIso k ↔ Excisive sq' := by
  have w : t ≫ g ≫ pushout.inl t' l' = l ≫ h ≫ pushout.inr t' l' := by
    rw [← Category.assoc, ← ht, Category.assoc, pushout.condition, ← Category.assoc,
      hl, Category.assoc]
  let φ := sq.desc _ _ w
  have : QuasiIso φ := quasiIso_pushout sq (.of_hasPushout t' l') f g h φ ht hl
    (sq.inl_desc _ _ _).symm (sq.inr_desc _ _ _).symm hf hg hh
  have e : φ ≫ pushout.desc r' b' sq'.w = k := by
    apply sq.hom_ext
    · rw [← Category.assoc, show r ≫ φ = _ from sq.inl_desc _ _ _, Category.assoc,
        pushout.inl_desc, hr]
    · rw [← Category.assoc, show b ≫ φ = _ from sq.inr_desc _ _ _, Category.assoc,
        pushout.inr_desc, hb]
  rw [← e, quasiIso_iff_comp_left]
  rfl

end EtaleHomotopy.Excision
