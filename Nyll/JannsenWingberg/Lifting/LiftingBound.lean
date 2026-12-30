/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Nyll.GaloisCohomology.Topology.ContinuousH1CocycleSurjectivity

/-! # Counting crossed homomorphisms in finite marked lifting problems

The degree-one cocycle-to-cohomology sequence gives the count of crossed homomorphisms.
Differences from a fixed lift identify the actual marked lifting fiber with that cocycle set.
-/

public section

noncomputable section

open CategoryTheory TopRep ContRepresentation
open scoped Topology

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem iCycles_one_injective (A : TopRep.{u} ℤ G) :
    Function.Injective ((homogeneousCochains A).iCycles 1) := by
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  exact (ModuleCat.mono_iff_injective (F.map ((homogeneousCochains A).iCycles 1))).mp
    inferInstance

omit [IsTopologicalGroup G] in
private theorem crossedHom_ext {A : TopRep.{u} ℤ G} {c d : CrossedHom A}
    (h : ∀ g, c.toFun g = d.toFun g) : c = d := by
  cases c
  cases d
  congr 1
  exact funext h

/-- Dehomogenization identifies the underlying set of degree-one cocycles with crossed
homomorphisms for the same continuous representation. -/
def crossedHomEquivCocycles (A : TopRep.{u} ℤ G) : CrossedHom A ≃ cocycles A 1 where
  toFun := CrossedHom.toCocycle
  invFun := crossedHomOfCocycle A
  left_inv c := crossedHom_ext (crossedHomOfCocycle_toCocycle A c)
  right_inv z := by
    apply iCycles_one_injective A
    rw [CrossedHom.iCycles_toCocycle]
    apply Subtype.ext
    ext g h
    exact (homogeneous_oneCocycle_eq_difference A z g h).symm

private def zeroCochainsEquiv (A : TopRep.{u} ℤ G)
    (hA : Continuous (fun ga : G × A => A.ρ ga.1 ga.2)) :
    (homogeneousCochains A).X 0 ≃ A where
  toFun σ := σ.val 1
  invFun a := ⟨⟨fun g => A.ρ g a, hA.comp (continuous_id.prodMk continuous_const)⟩, by
    intro g
    ext x
    change A.ρ g (A.ρ (g⁻¹ * x) a) = A.ρ x a
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
  left_inv σ := by
    apply Subtype.ext
    ext g
    have h := congrArg (fun f : C(G, A) => f g) (σ.property g)
    change A.ρ g (σ.val (g⁻¹ * g)) = σ.val g at h
    change A.ρ g (σ.val 1) = σ.val g
    rwa [inv_mul_cancel] at h
  right_inv a := by
    change A.ρ 1 a = a
    rw [map_one, one_apply_eq_self]

/-- The degree-one cardinal identity, with the principal crossed homomorphisms
accounted for by the actual degree-zero cohomology. -/
theorem card_crossedHom_mul_card_continuousH0 (A : TopRep.{u} ℤ G)
    (hA : Continuous (fun ga : G × A => A.ρ ga.1 ga.2)) :
    Nat.card (CrossedHom A) * Nat.card (continuousCohomology 0 A) =
      Nat.card A * Nat.card (continuousCohomology 1 A) := by
  let C := homogeneousCochains A
  let d₀ : C.X 0 →+ cocycles A 1 := (C.toCycles 0 1).hom.toLinearMap.toAddMonoidHom
  let q : cocycles A 1 →+ continuousCohomology 1 A := (π A 1).hom.toLinearMap.toAddMonoidHom
  have hd₀ (x : C.X 0) : C.iCycles 1 (d₀ x) = (C.d 0 1).hom x :=
    ConcreteCategory.congr_hom (C.toCycles_i 0 1) x
  have hker₀ (x : C.X 0) : x ∈ d₀.ker ↔ x ∈ (C.d 0 1).hom.ker := by
    change d₀ x = 0 ↔ (C.d 0 1).hom x = 0
    rw [← hd₀, ← map_zero ((C.iCycles 1).hom)]
    exact (iCycles_one_injective A).eq_iff.symm
  have hker₀card : Nat.card d₀.ker = Nat.card (continuousCohomology 0 A) := by
    let e₀ : d₀.ker ≃ (C.d 0 1).hom.ker :=
      { toFun := fun x => ⟨x.val, (hker₀ x.val).mp x.property⟩
        invFun := fun x => ⟨x.val, (hker₀ x.val).mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e₁ := Equiv.ofBijective (cocycles₀Iso A).hom
      (ConcreteCategory.bijective_of_isIso (cocycles₀Iso A).hom)
    let e₂ := Equiv.ofBijective (C.isoHomologyπ₀.hom)
      (ConcreteCategory.bijective_of_isIso (C.isoHomologyπ₀.hom))
    exact Nat.card_congr (e₀.trans (e₁.symm.trans e₂))
  have hd₀range : d₀.range = q.ker := by
    ext z
    change (∃ x, d₀ x = z) ↔ q z = 0
    constructor
    · rintro ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 0 1) x
    · intro hz
      obtain ⟨x, hx⟩ := exists_boundary_of_π_eq_zero A 0 z hz
      exact ⟨x, iCycles_one_injective A ((hd₀ x).trans hx)⟩
  have hq : Function.Surjective q := π_surjective A 1
  calc
    Nat.card (CrossedHom A) * Nat.card (continuousCohomology 0 A) =
        (Nat.card q.ker * Nat.card (continuousCohomology 1 A)) * Nat.card d₀.ker := by
      rw [Nat.card_congr (crossedHomEquivCocycles A),
        ← AddSubgroup.card_ker_mul_card_of_surjective (f := q) hq,
        hker₀card]
    _ = (Nat.card d₀.ker * Nat.card d₀.range) * Nat.card (continuousCohomology 1 A) := by
      rw [hd₀range]
      ac_rfl
    _ = Nat.card A * Nat.card (continuousCohomology 1 A) := by
      rw [AddSubgroup.card_ker_mul_card_range d₀, Nat.card_congr (zeroCochainsEquiv A hA)]

/-- The finite-coefficient Euler formula and the degree-two bound give an actual finite set
of crossed homomorphisms with the required power bound. -/
theorem finite_crossedHom_and_card_le_of_euler (A : TopRep.{u} ℤ G) (d : ℕ)
    [Finite A] [Finite (continuousCohomology 1 A)]
    (hA : Continuous (fun ga : G × A => A.ρ ga.1 ga.2))
    (hEuler : Nat.card (continuousCohomology 1 A) =
      Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) * Nat.card A ^ d)
    (h₂ : Nat.card (continuousCohomology 2 A) ≤ Nat.card A) :
    Finite (CrossedHom A) ∧ Nat.card (CrossedHom A) ≤ Nat.card A ^ (d + 2) := by
  let e₀ := Equiv.ofBijective (zeroIso A).hom (ConcreteCategory.bijective_of_isIso (zeroIso A).hom)
  have hfinite₀ : Finite (continuousCohomology 0 A) := Finite.of_injective e₀ e₀.injective
  have h₀pos : 0 < Nat.card (continuousCohomology 0 A) := Nat.card_pos
  have hc := card_crossedHom_mul_card_continuousH0 A hA
  have hpos : 0 < Nat.card (CrossedHom A) := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, zero_mul] at hc
    exact (mul_pos Nat.card_pos Nat.card_pos).ne' hc.symm
  refine ⟨(Nat.card_pos_iff.mp hpos).2, Nat.le_of_mul_le_mul_right ?_ h₀pos⟩
  rw [hc, hEuler]
  calc
    Nat.card A * (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
        Nat.card A ^ d) ≤ Nat.card A * (Nat.card (continuousCohomology 0 A) *
          Nat.card A * Nat.card A ^ d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂))
    _ = Nat.card A ^ (d + 2) * Nat.card (continuousCohomology 0 A) := by
      rw [pow_succ (Nat.card A) (d + 1), pow_succ (Nat.card A) d]
      ac_rfl

end ContinuousCohomology

namespace JannsenWingberg

open ContinuousCohomology
open scoped IsMulCommutative

universe u

variable {G H D : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [DiscreteTopology H] [Group D] [TopologicalSpace D]

/-- Continuous lifts of a fixed map through a given homomorphism. -/
abbrev MarkedLift (ρ : H →ₜ* D) (marking : G →ₜ* D) :=
  { f : G →ₜ* H // ρ.comp f = marking }

/-- Conjugation on the abelian kernel as a continuous integral linear map. -/
def kernelConjugationLinear (ρ : H →ₜ* D) [IsMulCommutative ρ.toMonoidHom.ker] (h : H) :
    Additive ρ.toMonoidHom.ker →L[ℤ] Additive ρ.toMonoidHom.ker where
  toLinearMap :=
    (MulAut.conjNormal (H := ρ.toMonoidHom.ker) h).toMonoidHom.toAdditive.toIntLinearMap
  cont := continuous_of_discreteTopology

/-- The action on the abelian kernel given by conjugation through the specified map. -/
@[expose] def liftingCoefficient (ρ : H →ₜ* D) [IsMulCommutative ρ.toMonoidHom.ker]
    (f₀ : G →ₜ* H) : TopRep.{u} ℤ G :=
  TopRep.of <| ContRepresentation.ofMonoidHom
    { toFun := fun g => kernelConjugationLinear ρ (f₀ g)
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        apply Additive.toMul.injective
        change MulAut.conjNormal (f₀ 1) x.toMul = x.toMul
        rw [map_one, map_one, MulAut.one_apply]
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro x
        apply Additive.toMul.injective
        change MulAut.conjNormal (f₀ (g * h)) x.toMul =
          MulAut.conjNormal (f₀ g) (MulAut.conjNormal (f₀ h) x.toMul)
        rw [map_mul, map_mul, MulAut.mul_apply] }

omit [IsTopologicalGroup G] in
private theorem continuous_kernelConjugation (ρ : H →ₜ* D) (f₀ : G →ₜ* H) :
    Continuous (fun ga : G × Additive ρ.toMonoidHom.ker =>
      Additive.ofMul (MulAut.conjNormal (f₀ ga.1) ga.2.toMul)) := by
  let f : G × Additive ρ.toMonoidHom.ker → H := fun ga => f₀ ga.1
  let x : G × Additive ρ.toMonoidHom.ker → H := fun ga => ga.2.toMul.val
  have hf : Continuous f := f₀.continuous_toFun.comp continuous_fst
  have hval : Continuous (fun t : Additive ρ.toMonoidHom.ker => t.toMul.val) :=
    continuous_subtypeVal
  have hx : Continuous x := hval.comp continuous_snd
  exact ((hf.mul hx).mul hf.inv).subtype_mk _

omit [IsTopologicalGroup G] in
/-- The conjugation action of a continuous lift on the abelian kernel is jointly continuous. -/
theorem liftingCoefficient_continuous (ρ : H →ₜ* D) [IsMulCommutative ρ.toMonoidHom.ker]
    (f₀ : G →ₜ* H) :
    let A := liftingCoefficient ρ f₀
    Continuous (fun ga : G × A => A.ρ ga.1 ga.2) :=
  continuous_kernelConjugation ρ f₀

variable (ρ : H →ₜ* D) (marking : G →ₜ* D) [IsMulCommutative ρ.toMonoidHom.ker]

omit [IsTopologicalGroup G] [DiscreteTopology H] [IsMulCommutative ρ.toMonoidHom.ker] in
private theorem markedLift_apply (f : MarkedLift ρ marking) (a : G) : ρ (f.val a) = marking a :=
  DFunLike.congr_fun f.property a

private def liftDifference (f₀ f : MarkedLift ρ marking) :
    CrossedHom (liftingCoefficient ρ f₀.val) := by
  let d (a : G) : ρ.toMonoidHom.ker := ⟨f.val a * (f₀.val a)⁻¹, by
    change ρ (f.val a * (f₀.val a)⁻¹) = 1
    rw [map_mul, map_inv, markedLift_apply ρ marking f, markedLift_apply ρ marking f₀,
      mul_inv_cancel]⟩
  refine ⟨fun a => Additive.ofMul (d a), ?_, ?_⟩
  · exact (f.val.continuous_toFun.mul f₀.val.continuous_toFun.inv).subtype_mk _
  · intro a b
    apply Additive.toMul.injective
    apply Subtype.ext
    change f.val (a * b) * (f₀.val (a * b))⁻¹ =
      (f.val a * (f₀.val a)⁻¹) * ↑(MulAut.conjNormal (f₀.val a) (d b))
    rw [MulAut.conjNormal_apply, map_mul, map_mul]
    change f.val a * f.val b * (f₀.val a * f₀.val b)⁻¹ =
      f.val a * (f₀.val a)⁻¹ * (f₀.val a * (f.val b * (f₀.val b)⁻¹) * (f₀.val a)⁻¹)
    group

private def translateLift (f₀ : MarkedLift ρ marking)
    (c : CrossedHom (liftingCoefficient ρ f₀.val)) : MarkedLift ρ marking := by
  let c₀ : G → Additive ρ.toMonoidHom.ker := c.toFun
  let d : G → H := fun a => (c₀ a).toMul.val
  have hd (a : G) : ρ (d a) = 1 := (c₀ a).toMul.property
  have hc (a b : G) : d (a * b) = d a * (f₀.val a * d b * (f₀.val a)⁻¹) := by
    have h := congrArg (fun x : Additive ρ.toMonoidHom.ker => x.toMul.val) (c.map_mul a b)
    change d (a * b) = d a * ↑(MulAut.conjNormal (f₀.val a) (c₀ b).toMul) at h
    rwa [MulAut.conjNormal_apply] at h
  refine ⟨⟨{ toFun := fun a => d a * f₀.val a
             map_one' := ?_
             map_mul' := ?_ }, ?_⟩, ?_⟩
  · change (c₀ 1).toMul.val * f₀.val 1 = 1
    rw [show c₀ 1 = 0 from c.map_one, map_one]
    exact one_mul 1
  · intro a b
    rw [hc, map_mul]
    group
  · have hdcont : Continuous d := continuous_subtypeVal.comp c.continuous_toFun
    exact hdcont.mul f₀.val.continuous_toFun
  · ext a
    change ρ (d a * f₀.val a) = marking a
    rw [map_mul, hd, one_mul, markedLift_apply ρ marking f₀]

/-- A nonempty fiber of continuous lifts of a fixed map through an abelian kernel is identified
with the actual continuous crossed homomorphisms by choosing one lift as origin. -/
def markedLiftEquivCrossedHom (f₀ : MarkedLift ρ marking) :
    MarkedLift ρ marking ≃ CrossedHom (liftingCoefficient ρ f₀.val) where
  toFun := liftDifference ρ marking f₀
  invFun := translateLift ρ marking f₀
  left_inv f := by
    apply Subtype.ext
    ext a
    change f.val a * (f₀.val a)⁻¹ * f₀.val a = f.val a
    rw [inv_mul_cancel_right]
  right_inv c := by
    apply ContinuousCohomology.crossedHom_ext
    intro a
    apply Additive.toMul.injective
    apply Subtype.ext
    let x : Additive ρ.toMonoidHom.ker := c.toFun a
    change x.toMul.val * f₀.val a * (f₀.val a)⁻¹ = x.toMul.val
    rw [mul_inv_cancel_right]

end JannsenWingberg
