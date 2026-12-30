/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.MonicDescent
import Nyll.SchemeTheory.RingTheory.CountableRootTower
import Nyll.SchemeTheory.RingTheory.NoetherianApproximation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AbsolutelyIntegrallyClosed.Vanishing

/-!
# Finite constant coefficients on affine schemes in positive characteristic

Over a countable noetherian base, adjoin one monic root at a time. Higher
cohomology with finite constant coefficients vanishes on the absolutely
integrally closed limit. By continuity the class dies at a finite stage.
Descend a killing cover one step at a time, then use continuity a second
time to dispense with countability and noetherianity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

private lemma killed_at_stage_of_absolutelyIntegrallyClosed
    {X : Scheme.{u}} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {M : AddCommGrpCat.{u + 1}} [Finite M]
    (e : F ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M)
    {q : ℕ} (hq : 0 < q) (x : Sheaf.H.{u + 1} F q)
    (D : ULift.{u} ℕ ⥤ CommRingCat.{u}) (a : Spec (D.obj (ULift.up 0)) ⟶ X)
    (hD : IsAbsolutelyIntegrallyClosed (colimit D : CommRingCat.{u})) :
    ∃ (i : ULift.{u} ℕ) (hi : ULift.up 0 ≤ i),
      KilledOver x (Spec.map (D.map (homOfLE hi)) ≫ a) := by
  let b := Spec.map (colimit.ι D (ULift.up 0)) ≫ a
  have hv : VanishesOn x b := etaleCohomologyRestrictionMap_eq_zero_of_iso b F x
    (constantIso b e).symm
    (AbsolutelyIntegrallyClosed.subsingleton_H_constantSheaf_smallEtale hD M q hq)
  obtain ⟨i, hi, hv⟩ := exists_vanishesOn_stage D (colimit.cocone D) (colimit.isColimit D)
    (ULift.up 0) a x hv
  exact ⟨i, hi, hv.killedOver⟩

variable {p : ℕ}

/-- The finite constant case for a countable noetherian ring. -/
theorem killsFiniteConstants_countable (R : Type u) [CommRing R] [Nontrivial R]
    [Countable R] [IsNoetherianRing R] (hp : p.Prime) (hp0 : (p : R) = 0) :
    KillsFiniteConstants (Spec (.of R)) := by
  intro M _ F e q hq x
  let P (S : Type u) [CommRing S] (g : R →+* S) := KilledOver x (Spec.map (CommRingCat.ofHom g))
  apply KilledOver.to_cover
  rw [← Spec.map_id]
  refine CountableRootTower.induction R P ?_ ?_
  · intro S _ _ g f hf hd h
    have hpS : (p : S) = 0 := by rw [← map_natCast g, hp0, map_zero]
    apply KilledOver.of_adjoinRoot (Spec.map (CommRingCat.ofHom g)) e hp hpS hf hd
    unfold P at h
    rw [CommRingCat.ofHom_comp, Spec.map_comp] at h
    exact h
  · intro D g hD
    obtain ⟨⟨n⟩, hi, hv⟩ := killed_at_stage_of_absolutelyIntegrallyClosed e hq x D
      (Spec.map (CommRingCat.ofHom g)) hD
    refine ⟨n, ?_⟩
    unfold P
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact hv

/-- The finite constant case on the spectrum of an arbitrary nonzero ring
in characteristic `p`. -/
theorem killsFiniteConstants_spec (R : Type u) [CommRing R] [Nontrivial R]
    (hp : p.Prime) (hp0 : (p : R) = 0) : KillsFiniteConstants (Spec (.of R)) :=
  CommRingCat.of_countable_noetherian (fun A ↦ KillsFiniteConstants (Spec A)) p
    (fun A _ _ _ _ ↦ killsFiniteConstants_countable A hp)
    (by
      intro I _ _ _ D c hc hs
      exact killsFiniteConstants_colimit D c hc hs) R hp0

/-- Every positive-degree class with finite constant coefficients on a
nonempty affine scheme over `𝔽ₚ` dies on a finite étale surjection. -/
theorem killsFiniteConstants_affine (X : Scheme.{u}) [IsAffine X] [Nonempty X]
    (hp : p.Prime) (hp0 : (p : Γ(X, ⊤)) = 0) : KillsFiniteConstants X := by
  have : Nontrivial Γ(X, ⊤) :=
    (X.presheaf.germ ⊤ (Classical.arbitrary X) trivial).hom.domain_nontrivial
  intro M _ F e q hq x
  apply KilledByFiniteEtale.of_restriction X.isoSpec.inv
  exact killsFiniteConstants_spec Γ(X, ⊤) hp hp0 M _ (constantIso _ e) q hq _

end AlgebraicGeometry.EtaleKPiOne
