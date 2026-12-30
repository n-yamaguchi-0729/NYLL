/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.JannsenWingberg.Lifting.FiniteScalarCentralLift

/-! # Recombining lifts through elementary abelian central kernels -/

public section

noncomputable section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open scoped IsMulCommutative

universe u

variable {p m : ℕ}
local notation "R" => Multiplicative (ZMod p)
local notation "K" => Multiplicative (Fin m → ZMod p)

private def kernelCoordinate (i : Fin m) : K →* R :=
  (Pi.evalAddMonoidHom (fun _ : Fin m => ZMod p) i).toMultiplicative

private theorem kernelCoordinate_surjective (i : Fin m) :
    Function.Surjective (kernelCoordinate (p := p) i) := by
  intro a
  refine ⟨Multiplicative.ofAdd (Pi.single i a.toAdd), ?_⟩
  apply Multiplicative.toAdd.injective
  change (Pi.single i a.toAdd : Fin m → ZMod p) i = a.toAdd
  rw [Pi.single_eq_same]

section Recombination

variable {E V H : Type u} [Group E] [TopologicalSpace E] [DiscreteTopology E]
  [Group V] [TopologicalSpace V] [DiscreteTopology V] [Group H] [TopologicalSpace H]

/-- If every scalar central quotient of an elementary abelian central extension admits a
continuous lift of the given marking, the original extension admits a continuous lift. -/
theorem exists_lift_of_scalar_quotient_lifts
    (q : E →ₜ* V) (hq : Function.Surjective q) (r : H →ₜ* V)
    (ι : K →* E) (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E)
    (hScalar : ∀ (N : Subgroup E) [N.Normal] (hN : N ≤ q.toMonoidHom.ker)
      (j : R →* E ⧸ N), Function.Injective j →
      j.range = (ProCGroups.QuotientGroup.liftₜ N q hN).toMonoidHom.ker →
      j.range ≤ Subgroup.center (E ⧸ N) →
      ∃ f : H →ₜ* E ⧸ N, (ProCGroups.QuotientGroup.liftₜ N q hN).comp f = r) :
    ∃ f : H →ₜ* E, q.comp f = r := by
  let N (i : Fin m) : Subgroup E := (kernelCoordinate (p := p) i).ker.map ι
  have hNRange (i : Fin m) : N i ≤ ι.range := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hN (i : Fin m) : N i ≤ q.toMonoidHom.ker := (hNRange i).trans_eq hRange
  let : ∀ i : Fin m, (N i).Normal := fun i => ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.mp (hCentral (hNRange i hx)) g, mul_inv_cancel_right]
    exact hx⟩
  let P (i : Fin m) : E →ₜ* E ⧸ N i := ProCGroups.ContinuousMonoidHom.quotientMk (N i)
  let D (i : Fin m) : E ⧸ N i →ₜ* V := ProCGroups.QuotientGroup.liftₜ (N i) q (hN i)
  let A (i : Fin m) : K →* E ⧸ N i := (P i).toMonoidHom.comp ι
  have hD (i : Fin m) (x : E) : D i (P i x) = q x :=
    ProCGroups.QuotientGroup.liftₜ_apply_mk (N i) q (hN i) x
  have hKer (i : Fin m) : (A i).ker = (kernelCoordinate (p := p) i).ker := by
    ext a
    change ((ι a : E) : E ⧸ N i) = 1 ↔ a ∈ (kernelCoordinate (p := p) i).ker
    rw [QuotientGroup.eq_one_iff (N := N i)]
    constructor
    · rintro ⟨b, hb, hab⟩
      exact hι hab ▸ hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  let e₀ (i : Fin m) : K ⧸ (kernelCoordinate (p := p) i).ker ≃* R :=
    QuotientGroup.quotientKerEquivOfSurjective _ (kernelCoordinate_surjective i)
  let e₁ (i : Fin m) : K ⧸ (kernelCoordinate (p := p) i).ker ≃* (A i).range :=
    (QuotientGroup.quotientMulEquivOfEq (hKer i).symm).trans
      (QuotientGroup.quotientKerEquivRange (A i))
  let e (i : Fin m) : R ≃* (A i).range := (e₀ i).symm.trans (e₁ i)
  let j (i : Fin m) : R →* E ⧸ N i := (A i).range.subtype.comp (e i).toMonoidHom
  have hj (i : Fin m) : Function.Injective (j i) := fun _ _ h =>
    (e i).injective (Subtype.ext h)
  have hjA (i : Fin m) (a : K) : j i (kernelCoordinate (p := p) i a) = A i a := by
    let x := QuotientGroup.mk' (kernelCoordinate (p := p) i).ker a
    have hx : e₀ i x = kernelCoordinate (p := p) i a := rfl
    change (e₁ i ((e₀ i).symm (kernelCoordinate (p := p) i a))).val = _
    rw [← hx, (e₀ i).symm_apply_apply]
    rfl
  have hRangeA (i : Fin m) : (A i).range = (D i).toMonoidHom.ker := by
    change (A i).range = (ProCGroups.QuotientGroup.liftₜ (N i) q (hN i)).toMonoidHom.ker
    rw [ProCGroups.QuotientGroup.liftₜ_toMonoidHom, QuotientGroup.ker_lift, ← hRange]
    exact (MonoidHom.map_range ((P i).toMonoidHom) ι).symm
  have hRangej (i : Fin m) : (j i).range = (D i).toMonoidHom.ker := by
    rw [← hRangeA i]
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      exact (e i c).property
    · intro hz
      exact ⟨(e i).symm ⟨z, hz⟩, congrArg Subtype.val ((e i).apply_symm_apply ⟨z, hz⟩)⟩
  have hCenterj (i : Fin m) : (j i).range ≤ Subgroup.center (E ⧸ N i) := by
    intro z hz
    have hzA : z ∈ (A i).range := by
      rw [hRangeA i, ← hRangej i]
      exact hz
    obtain ⟨a, rfl⟩ := hzA
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N i) y
    change P i x * P i (ι a) = P i (ι a) * P i x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hCentral ⟨a, rfl⟩) x]
  have hlift (i : Fin m) : ∃ f : H →ₜ* E ⧸ N i, (D i).comp f = r :=
    hScalar (N i) (hN i) (j i) (hj i) (hRangej i) (hCenterj i)
  choose f hf using hlift
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  have hsCont : Continuous (fun g : H => s (r g)) :=
    (continuous_of_discreteTopology (f := s)).comp r.continuous_toFun
  let : ∀ i : Fin m, DiscreteTopology (E ⧸ N i) := fun _ =>
    QuotientGroup.discreteTopology (isOpen_discrete _)
  let residue (i : Fin m) (g : H) : E ⧸ N i := f i g * (P i (s (r g)))⁻¹
  have hResidue (i : Fin m) (g : H) : residue i g ∈ (A i).range := by
    rw [hRangeA i]
    apply MonoidHom.mem_ker.mpr
    have hfg : D i (f i g) = r g := DFunLike.congr_fun (hf i) g
    change D i (f i g * (P i (s (r g)))⁻¹) = 1
    rw [map_mul, map_inv, hfg, hD, hs, mul_inv_cancel]
  let b (g : H) : Fin m → ZMod p := fun i => ((e i).symm ⟨residue i g, hResidue i g⟩).toAdd
  let F (g : H) : E := ι (Multiplicative.ofAdd (b g)) * s (r g)
  have hMark (g : H) : q (F g) = r g := by
    have hb : ι (Multiplicative.ofAdd (b g)) ∈ q.toMonoidHom.ker := hRange ▸ ⟨_, rfl⟩
    change q (ι (Multiplicative.ofAdd (b g)) * s (r g)) = _
    rw [map_mul, show q (ι (Multiplicative.ofAdd (b g))) = 1 from MonoidHom.mem_ker.mp hb,
      hs, one_mul]
  have hProj (i : Fin m) (g : H) : P i (F g) = f i g := by
    change P i (ι (Multiplicative.ofAdd (b g)) * s (r g)) = _
    rw [map_mul]
    change A i (Multiplicative.ofAdd (b g)) * P i (s (r g)) = _
    rw [← hjA]
    have hr : j i (kernelCoordinate (p := p) i (Multiplicative.ofAdd (b g))) = residue i g :=
      congrArg Subtype.val ((e i).apply_symm_apply ⟨residue i g, hResidue i g⟩)
    rw [hr]
    exact inv_mul_cancel_right (f i g) (P i (s (r g)))
  have hSeparate {x y : E} (hqxy : q x = q y) (hxy : ∀ i : Fin m, P i x = P i y) : x = y := by
    have hxyK : x * y⁻¹ ∈ q.toMonoidHom.ker := MonoidHom.mem_ker.mpr (by
      change q (x * y⁻¹) = 1
      rw [map_mul, map_inv, hqxy, mul_inv_cancel])
    obtain ⟨a, ha⟩ := hRange.symm ▸ hxyK
    have haOne : a = 1 := by
      apply Multiplicative.toAdd.injective
      funext i
      have hA : A i a = 1 := by
        change P i (ι a) = 1
        rw [ha, map_mul, map_inv, hxy, mul_inv_cancel]
      have ha_i := hj i ((hjA i a).trans (hA.trans (map_one (j i)).symm))
      exact congrArg Multiplicative.toAdd ha_i
    apply mul_inv_eq_one.mp
    rw [← ha, haOne, map_one]
  have hMul (x y : H) : F (x * y) = F x * F y := by
    apply hSeparate
    · simp only [map_mul, hMark]
    · intro i
      simp only [map_mul, hProj]
  have hbCont : Continuous b := by
    apply continuous_pi
    intro i
    have hResCont : Continuous (residue i) :=
      (f i).continuous_toFun.mul (((P i).continuous_toFun.comp hsCont).inv)
    exact (continuous_of_discreteTopology (f := fun x : (A i).range => ((e i).symm x).toAdd)).comp
      (hResCont.subtype_mk (hResidue i))
  have hF : Continuous F :=
    ((continuous_of_discreteTopology (f := fun c : Fin m → ZMod p =>
      ι (Multiplicative.ofAdd c))).comp hbCont).mul hsCont
  exact ⟨⟨MonoidHom.mk' F hMul, hF⟩, ContinuousMonoidHom.ext hMark⟩

end Recombination

section Transport

variable {d : ℕ} [Fact p.Prime]
local notation "V" => Multiplicative (Fin d → ZMod p)

variable {E G H : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

/-- A comparison preserving the coordinate cup and Bockstein classes transports continuous
lifts through a finite elementary abelian central kernel. -/
theorem exists_elementary_central_lift_of_coordinate_cup_bockstein
    (q : E →ₜ* V) (hq : Function.Surjective q) (r : G →ₜ* V) (r' : H →ₜ* V)
    (ι : K →* E) (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E)
    (compare : continuousCohomologyZModPLifted p G 2 →+ continuousCohomologyZModPLifted p H 2)
    (hBockstein : ∀ i,
      compare (modPBockstein p
        (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))) =
        modPBockstein p (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter i)))
    (hCup : ∀ i j, compare (continuousH1CupClassLifted
      (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))
      (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter j))) =
        continuousH1CupClassLifted
          (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter i))
          (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  obtain ⟨f, hf⟩ := hLift
  apply exists_lift_of_scalar_quotient_lifts q hq r' ι hι hRange hCentral
  intro N _ hN j hj hRangej hCentralj
  let : DiscreteTopology (E ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let P := ProCGroups.ContinuousMonoidHom.quotientMk N
  let D := ProCGroups.QuotientGroup.liftₜ N q hN
  have hD : Function.Surjective D :=
    QuotientGroup.lift_surjective_of_surjective N q.toMonoidHom hq hN
  have hfQ : D.comp (P.comp f) = r := by
    apply ContinuousMonoidHom.ext
    intro g
    exact (ProCGroups.QuotientGroup.liftₜ_apply_mk N q hN (f g)).trans (DFunLike.congr_fun hf g)
  exact exists_lift_of_coordinate_cup_bockstein D hD r r' j hj hRangej hCentralj
    compare hBockstein hCup ⟨P.comp f, hfQ⟩

/-- The transport theorem for an intrinsic finite central kernel of exponent dividing `p`.
A finite vector-space basis supplies its scalar coordinates. -/
theorem exists_prime_exponent_central_lift_of_coordinate_cup_bockstein
    (q : E →ₜ* V) [Finite q.toMonoidHom.ker] (hq : Function.Surjective q)
    (r : G →ₜ* V) (r' : H →ₜ* V)
    (hCentral : q.toMonoidHom.ker ≤ Subgroup.center E)
    (hExponent : ∀ a : q.toMonoidHom.ker, a ^ p = 1)
    (compare : continuousCohomologyZModPLifted p G 2 →+ continuousCohomologyZModPLifted p H 2)
    (hBockstein : ∀ i,
      compare (modPBockstein p
        (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))) =
        modPBockstein p (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter i)))
    (hCup : ∀ i j, compare (continuousH1CupClassLifted
      (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))
      (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter j))) =
        continuousH1CupClassLifted
          (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter i))
          (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  let : IsMulCommutative q.toMonoidHom.ker := ⟨⟨fun x y => Subtype.ext
    (Subgroup.mem_center_iff.mp (hCentral y.property) x.val)⟩⟩
  let B := Additive q.toMonoidHom.ker
  let : Module (ZMod p) B := AddCommGroup.zmodModule (fun x => hExponent x.toMul)
  let I : Type := Module.Basis.ofVectorSpaceIndex (ZMod p) B
  let indexFintype : Fintype I := Fintype.ofFinite I
  let indexEquiv : I ≃ Fin (@Fintype.card I indexFintype) := @Fintype.equivFin I indexFintype
  let b₀ : Module.Basis I (ZMod p) B := Module.Basis.ofVectorSpace (ZMod p) B
  let b := b₀.reindex indexEquiv
  let e := AddEquiv.toMultiplicativeLeft b.equivFun.symm.toAddEquiv
  let ι := q.toMonoidHom.ker.subtype.comp e.toMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hRange : ι.range = q.toMonoidHom.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  exact exists_elementary_central_lift_of_coordinate_cup_bockstein q hq r r' ι hι hRange
    (hRange.symm ▸ hCentral) compare hBockstein hCup hLift

end Transport

section IntegralTransport

variable {d : ℕ}
variable {E G H : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

/-- An integral cup and Bockstein comparison transports the same prescribed
first-layer map through a central extension with finite free cyclic kernel.
The original coordinate quotients are recombined into one continuous lift. -/
theorem exists_free_central_lift_of_coordinate_integral_cup_bockstein
    (Q : ℕ+)
    (q : E →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ))) (hq : Function.Surjective q)
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (r' : H →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (ι : Multiplicative (Fin m → ZMod (Q : ℕ)) →* E)
    (hι : Function.Injective ι) (hRange : ι.range = q.toMonoidHom.ker)
    (hCentral : ι.range ≤ Subgroup.center E)
    (compare : continuousCohomologyZModPLifted (Q : ℕ) G 2 →+
      continuousCohomologyZModPLifted (Q : ℕ) H 2)
    (hBockstein : ∀ i,
      compare (integralBockstein Q
        (continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i))) =
        integralBockstein Q
          (continuousH1ZModRestriction (p := (Q : ℕ)) r' (finiteCoordinateCharacter i)))
    (hCup : ∀ i j, compare (continuousH1CupClassLifted
      (continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i))
      (continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter j))) =
        continuousH1CupClassLifted
          (continuousH1ZModRestriction (p := (Q : ℕ)) r' (finiteCoordinateCharacter i))
          (continuousH1ZModRestriction (p := (Q : ℕ)) r' (finiteCoordinateCharacter j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  obtain ⟨f, hf⟩ := hLift
  apply exists_lift_of_scalar_quotient_lifts q hq r' ι hι hRange hCentral
  intro N _ hN j hj hRangej hCentralj
  let : DiscreteTopology (E ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let P := ProCGroups.ContinuousMonoidHom.quotientMk N
  let D := ProCGroups.QuotientGroup.liftₜ N q hN
  have hD : Function.Surjective D :=
    QuotientGroup.lift_surjective_of_surjective N q.toMonoidHom hq hN
  have hfQ : D.comp (P.comp f) = r := by
    apply ContinuousMonoidHom.ext
    intro g
    exact (ProCGroups.QuotientGroup.liftₜ_apply_mk N q hN (f g)).trans (DFunLike.congr_fun hf g)
  exact exists_lift_of_coordinate_integral_cup_bockstein Q D hD r r' j hj hRangej hCentralj
    compare hBockstein hCup ⟨P.comp f, hfQ⟩

end IntegralTransport

end JannsenWingberg
