/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DivisionFactorTwist
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.SectionTranslation

/-!
# Deck transformations attached to constant labels

A label defines an actual section of the unit fibre over the coefficient
ring. Right translation by this section is an automorphism of the étale
factor over the original group. On a geometric fibre its action uses any
torsion point with the specified label.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra ProCGroups

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable {G : RelativeGroupLaw R f} {m : ℕ+} {C : Type u} [AddCommGroup C]
variable {π : G.schemeKer m ⟶ Spec (.of (Multiplicative C → R))}
variable (A : G.ConstantMultiplicationFactor m (Spec.algebraMap R (Multiplicative C → R)) π)

local notation "e" => Subtype.val (G.one (𝟙 (Spec (CommRingCat.of R))))
local notation "P" => Multiplicative C

/-- The label section in the actual pullback over the unit. -/
def labelSection (c : C) : Spec (.of R) ⟶ pullback A.r e :=
  Spec.map (CommRingCat.ofHom
    (Pi.evalAlgHom R (fun _ : P => R) (Multiplicative.ofAdd c)).toRingHom) ≫ A.unitIso.inv

omit [AddCommGroup C] in
/-- The label section lies over the identity map of the coefficient base. -/
theorem labelSection_snd (c : C) :
    A.labelSection c ≫ pullback.snd A.r e = 𝟙 _ := by
  let ε := Pi.evalAlgHom R (fun _ : P => R) (Multiplicative.ofAdd c)
  have h : CommRingCat.ofHom (algebraMap R (P → R)) ≫ CommRingCat.ofHom ε.toRingHom =
      𝟙 (CommRingCat.of R) := CommRingCat.hom_ext ε.comp_algebraMap
  rw [labelSection, ← A.unitIso_over, Category.assoc, Iso.inv_hom_id_assoc,
    Spec.algebraMap, ← Spec.map_comp, h, Spec.map_id]

omit [AddCommGroup C] in
/-- The original section of the quotient has trivial image under projection. -/
theorem labelSection_fst_comp (c : C) :
    (A.labelSection c ≫ pullback.fst A.r e) ≫ A.r = e := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, A.labelSection_snd,
    Category.id_comp]

/-- The point on the quotient corresponding to a constant label. -/
def labelPoint (c : C) : SchemeHomOver (𝟙 (Spec (.of R))) (A.r ≫ f) :=
  ⟨A.labelSection c ≫ pullback.fst A.r e, by
    rw [← Category.assoc, A.labelSection_fst_comp]
    exact (G.one (𝟙 _)).property⟩

/-- The actual deck automorphism of the finite étale factor. -/
def labelDeck (c : C) : A.Q ⟶ A.Q :=
  (A.law.sectionTranslation (A.labelPoint c)).val

/-- Translation on the quotient is invertible over the original base ring. -/
instance isIso_labelDeck (c : C) : IsIso (A.labelDeck c) :=
  isIso_sectionTranslation A.law (A.labelPoint c)

omit [AddCommGroup C] in
/-- The translation preserves the projection to the original group. -/
theorem labelDeck_over (c : C) : A.labelDeck c ≫ A.r = A.r :=
  A.law.sectionTranslation_comp_of_kernel (A.labelPoint c) G _ A.isHom_r
    (Subtype.ext (A.labelSection_fst_comp c))

variable (hc : G.IsCommutative) (T : Type u) [Field T] [Algebra R T]
variable (s : torsionLevel (G.AlgPoints hc T) m →+ C)
variable (hs : ∀ x : torsionLevel (G.AlgPoints hc T) m,
  ((G.torsionLevelEquivAlgSchemeKerPoints hc T m x).val ≫ A.unitMap) ≫ A.unitIso.hom =
    constantDivisionSection R T (s x))

local notation "M" => G.AlgPoints hc T
local notation "t" => Spec.algebraMap R T

include hs in
/-- The restriction of a label point agrees with the quotient of each
torsion point with that label. -/
theorem sectionPoint_labelPoint (w : torsionLevel M m) :
    sectionPoint (A.labelPoint (s w)) t = A.factorPoint hc T w.val := by
  apply Subtype.ext
  rw [A.factorPoint_torsion hc T s hs w]
  change t ≫ (A.labelSection (s w) ≫ pullback.fst A.r e) = _
  simp only [labelSection, constantDivisionSection, Category.assoc]

include hs in
/-- On actual quotient points the twisted coefficient action is
precomposition by the coefficient map followed by the negative deck
translation, with the sign fixed on the original kernel labels. -/
theorem factorTwist_val {z : M} (σ : T →ₐ[R] T) (hz : AlgPoints.map σ z = z)
    (w : torsionLevel M m) (y : A.factorFiber hc T z) :
    (A.factorTwist hc T σ hz w y).val.val =
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.val.val) ≫ A.labelDeck (-s w) := by
  have h := A.law.sectionTranslation_apply (A.labelPoint (s (-w)))
    (AlgPoints.mapPoint σ y.val)
  rw [A.sectionPoint_labelPoint hc T s hs, map_neg] at h
  exact congrArg Subtype.val h.symm

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
