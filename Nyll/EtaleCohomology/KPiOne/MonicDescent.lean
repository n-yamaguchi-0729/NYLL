/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.EtaleNeighbourhood
public import Nyll.SchemeTheory.Etale.Multisection.MonicDivisor
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Descending a killing cover through a monic root adjunction

Suppose a class dies on a finite étale cover of a monic divisor in the
affine line. Lift that cover to an étale scheme over the line. On a suitable
étale neighbourhood of the cover the original class vanishes by Gabber's
theorem. A finite étale multisection of this neighbourhood kills the class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {X : Scheme.{u}} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
variable {q : ℕ} {x : Sheaf.H.{u + 1} F q} {R : Type u} [CommRing R]

/-- Killing on a finite étale extension of the indicated affine scheme. -/
def KilledOver (x : Sheaf.H.{u + 1} F q) (a : Spec (.of R) ⟶ X) : Prop :=
  ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E), Module.Finite R E ∧
    Algebra.Etale R E ∧ Module.FaithfullyFlat R E ∧
    VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ a)

/-- The identity extension suffices for a class which is already zero. -/
lemma VanishesOn.killedOver {a : Spec (.of R) ⟶ X} (h : VanishesOn x a) : KilledOver x a :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h.comp _⟩

/-- A finite, faithfully flat, étale algebra gives a finite étale surjection. -/
lemma KilledOver.to_cover {F : Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u + 1}}
    {x : Sheaf.H.{u + 1} F q} (h : KilledOver x (𝟙 (Spec (.of R)))) :
    KilledByFiniteEtale x := by
  obtain ⟨E, _, _, hE, he, hf, hv⟩ := h
  let g := CommRingCat.ofHom (algebraMap R E)
  rw [Category.comp_id] at hv
  refine ⟨Spec (.of E), Spec.map g, (IsFinite.SpecMap_iff g).mpr ?_,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_,
    ((flat_and_surjective_SpecMap_iff g).mpr ?_).2, hv⟩
  · exact RingHom.finite_algebraMap.mpr hE
  · exact RingHom.etale_algebraMap.mpr he
  · exact RingHom.faithfullyFlat_algebraMap_iff.mpr hf

private lemma vanishesOn_tower_iff (S T : Type u) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (a : Spec (.of R) ⟶ X) :
    VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ a) ↔
    VanishesOn x (Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ a) := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq R S T]

/-- Descent of the finite étale killing condition along the adjunction of
one root of a monic polynomial of positive degree. -/
theorem KilledOver.of_adjoinRoot [IsNoetherianRing R] (a : Spec (.of R) ⟶ X)
    {M : AddCommGrpCat.{u + 1}} [Finite M]
    (e : F ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M)
    {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) {f : _root_.Polynomial R}
    (hf : f.Monic) (hd : 0 < f.natDegree)
    (h : KilledOver x (Spec.map (CommRingCat.ofHom (AdjoinRoot.of f)) ≫ a)) :
    KilledOver x a := by
  obtain ⟨D, _, _, hD, he, hs, hv⟩ := h
  let := ((algebraMap (AdjoinRoot f) D).comp (AdjoinRoot.of f)).toAlgebra
  have : IsScalarTower R (AdjoinRoot f) D := IsScalarTower.of_algebraMap_eq' rfl
  have hD' := (vanishesOn_tower_iff (x := x) (AdjoinRoot f) D a).mp hv
  obtain ⟨C, _, _, I, ⟨φ⟩, hC⟩ :=
    Algebra.EtaleMultisection.exists_neighbourhood_with_multisections hf hd hp hp0 D
  have hI := (vanishesOn_tower_iff (x := x) C (C ⧸ I) a).mpr
    (hD'.of_algHom φ.symm.toAlgHom)
  obtain ⟨B, _, _, hB, ⟨σ⟩, hvB⟩ :=
    exists_vanishesOn_neighbourhood I (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ a) e hI
  let := ((algebraMap C B).comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨E, _, _, hE, heE, hsE, ⟨g⟩⟩ := hC B σ
  exact ⟨E, inferInstance, inferInstance, hE, heE, hsE,
    ((vanishesOn_tower_iff (x := x) C B a).mp hvB).of_algHom g⟩

end AlgebraicGeometry.EtaleKPiOne
