/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.Theorem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.TorsionOfConstructible
public import Nyll.EtaleCohomology.KPiOne.DirectedLimits
import Nyll.SchemeTheory.RingTheory.DirectedEtalePresentation

/-!
# From the closed fibre to an étale neighbourhood

For finite constant coefficients, restriction to the closed fibre of a
henselian pair is injective by Gabber's theorem. Continuity then gives an
actual affine étale neighbourhood on which the class vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {X : Scheme.{u}} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
variable {q : ℕ} {x : Sheaf.H.{u + 1} F q} {R : Type u} [CommRing R]

private lemma spec_comp_algHom {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (g : S →ₐ[R] T) (a : Spec (.of R) ⟶ X) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ a := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show g.toRingHom.comp (algebraMap R S) = algebraMap R T from RingHom.ext g.commutes]

/-- Vanishing on an affine algebra passes to any algebra it maps to. -/
theorem VanishesOn.of_algHom {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] {a : Spec (.of R) ⟶ X}
    (h : VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ a))
    (g : S →ₐ[R] T) :
    VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ a) := by
  rw [← spec_comp_algHom g a]
  exact h.comp _

private lemma exists_etale_stage (A : CommAlgCat.{u} R) (hA : (CommAlgCat.etale R).ind.{u} A)
    (a : Spec (.of R) ⟶ X)
    (h : VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ a)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Algebra.Etale R B ∧
      Nonempty (B →ₐ[R] A) ∧ VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ a) := by
  obtain ⟨I, _, _, _, D, ι, ⟨hc⟩, he⟩ := CommAlgCat.exists_directed_etale_presentation A hA
  let i₀ := Classical.arbitrary I
  let U := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  let a₀ := Spec.map (CommRingCat.ofHom (algebraMap R (D.obj i₀))) ≫ a
  rw [← spec_comp_algHom (ι.app i₀).hom a] at h
  obtain ⟨i, hi, hv⟩ := exists_vanishesOn_stage (D ⋙ U) _ hc i₀ a₀ x h
  refine ⟨D.obj i, inferInstance, inferInstance, he i, ⟨(ι.app i).hom⟩, ?_⟩
  rw [← spec_comp_algHom (D.map (homOfLE hi)).hom a]
  exact hv

private lemma vanishesOn_henselization (I : Ideal R) (a : Spec (.of R) ⟶ X)
    {M : AddCommGrpCat.{u + 1}} [Finite M]
    (e : F ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M)
    (h : VanishesOn x (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a)) :
    VanishesOn x
      (Spec.map (CommRingCat.ofHom (algebraMap R (_root_.henselization R I : Type u))) ≫ a) := by
  let H := (_root_.henselization R I : Type u)
  let J := I.map (algebraMap R H)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R H)) ≫ a
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have ht := Stacks.Torsion.torsionSheafProperty_of_iso _ (constantIso b e).symm
    (Stacks.Torsion.torsionSheafProperty_constantSheaf _ M)
  have hinj := (etaleCohomologyRestrictionMap_bijective_of_henselianPair H J
    (henselianPair_henselization R I) _ ht q).injective
  apply hinj
  rw [map_zero]
  apply (vanishesOn_restriction_iff i).mpr
  let g := Ideal.quotientMap J (algebraMap R H) (Ideal.le_comap_map (I := I))
  have he : i ≫ b = Spec.map (CommRingCat.ofHom g) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a := by
    dsimp only [i, b]
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, Ideal.quotientMap_comp_mk]
  rw [he]
  exact h.comp _

/-- A class with finite constant coefficients killed on the closed subscheme
is killed on an affine étale neighbourhood with a section over that subscheme. -/
theorem exists_vanishesOn_neighbourhood (I : Ideal R) (a : Spec (.of R) ⟶ X)
    {M : AddCommGrpCat.{u + 1}} [Finite M]
    (e : F ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M)
    (h : VanishesOn x (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Algebra.Etale R B ∧
      Nonempty (B →ₐ[R] R ⧸ I) ∧
      VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ a) := by
  obtain ⟨B, _, _, he, ⟨g⟩, hv⟩ := exists_etale_stage
    (CommAlgCat.of R (_root_.henselization R I : Type u)) (ind_henselization R I) a
    (vanishesOn_henselization I a e h)
  exact ⟨B, inferInstance, inferInstance, he, ⟨(henselizationAugmentation I).comp g⟩, hv⟩

end AlgebraicGeometry.EtaleKPiOne
