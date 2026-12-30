/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom
public import Nyll.JannsenWingberg.Profinite.ProfinitePower

/-! # Continuous crossed homomorphisms on the profinite integers -/

public section

namespace JannsenWingberg

open ClassFormation ContRepresentation ContinuousCohomology Topology

variable (A : TopRep.{0} ℤ ZHatMul) [Finite A] [DiscreteTopology A]
variable (hA : Continuous (fun ga : ZHatMul × A => A.ρ ga.1 ga.2))

local notation "σ" => (Multiplicative.ofAdd (1 : ZHat))

/-- Evaluation on the topological generator identifies continuous crossed homomorphisms
on the profinite integers with the underlying finite discrete coefficient group. -/
noncomputable def zHatCrossedHomEquiv : CrossedHom A ≃ A := by
  let : Module ℤ A := A.hV2
  let U := (Module.End ℤ A)ˣ
  let evaluate (v : U) : A → A := fun a => (v.val : Module.End ℤ A) a
  have hInjective : Function.Injective evaluate :=
    DFunLike.coe_injective.comp Units.val_injective
  let : Finite U := Finite.of_injective evaluate hInjective
  let : TopologicalSpace U := TopologicalSpace.induced evaluate inferInstance
  have hEmbed : IsEmbedding evaluate := ⟨⟨rfl⟩, hInjective⟩
  let : DiscreteTopology U := hEmbed.discreteTopology
  let action : U →* MulAut (Multiplicative A) :=
    (MulAutMultiplicative A).symm.toMonoidHom.comp (DistribMulAction.toAddAut U A)
  let D := Multiplicative A ⋊[action] U
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := discreteTopology_bot _
  let ρ : ZHatMul →* U := A.ρ.toRepresentation.asGroupHom
  have hρ : Continuous ρ := hEmbed.isInducing.continuous_iff.mpr (continuous_pi fun a => by
    change Continuous (fun g : ZHatMul => A.ρ g a)
    exact hA.comp (continuous_id.prodMk continuous_const))
  let r : ZHatMul →ₜ* U := ⟨ρ, hρ⟩
  let right : D →ₜ* U := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let graph (c : CrossedHom A) : ZHatMul →ₜ* D :=
    { toFun := fun g => ⟨Multiplicative.ofAdd (c.toFun g), ρ g⟩
      map_one' := SemidirectProduct.ext (congrArg Multiplicative.ofAdd c.map_one) (map_one ρ)
      map_mul' := fun g h => SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd (c.map_mul g h)) (map_mul ρ g h)
      continuous_toFun :=
        (continuous_of_discreteTopology : Continuous
          (SemidirectProduct.equivProd.symm : Multiplicative A × U → D)).comp
          (c.continuous_toFun.prodMk hρ) }
  let power (a : A) : ZHatMul →ₜ* D := profinitePowerHom ⟨Multiplicative.ofAdd a, ρ σ⟩
  have hRight (a : A) : right.comp (power a) = r := by
    apply zHatMul_continuousHom_ext
    change (profinitePower (⟨Multiplicative.ofAdd a, ρ σ⟩ : D) 1).right = ρ σ
    rw [profinitePower_one]
  let lift (a : A) : CrossedHom A :=
    { toFun := fun g => (power a g).left.toAdd
      continuous_toFun := (continuous_of_discreteTopology : Continuous fun x : D => x.left.toAdd)
        |>.comp (power a).continuous_toFun
      map_mul := fun g h => by
        have hg : (power a g).right = ρ g := DFunLike.congr_fun (hRight a) g
        rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, hg]
        rfl }
  apply Equiv.ofBijective (fun c : CrossedHom A => c.toFun σ)
  constructor
  · intro c d h
    have he : graph c = graph d := zHatMul_continuousHom_ext
      (SemidirectProduct.ext (congrArg Multiplicative.ofAdd h) rfl)
    have hf : c.toFun = d.toFun := funext fun g =>
      congrArg (fun x : D => x.left.toAdd) (DFunLike.congr_fun he g)
    cases c
    cases d
    congr 1
  · intro a
    refine ⟨lift a, ?_⟩
    change (profinitePower (⟨Multiplicative.ofAdd a, ρ σ⟩ : D) 1).left.toAdd = a
    rw [profinitePower_one]
    rfl

@[simp] theorem zHatCrossedHomEquiv_apply (c : CrossedHom A) :
    zHatCrossedHomEquiv A hA c = c.toFun σ := by
  unfold zHatCrossedHomEquiv
  rfl

include hA in
/-- The number of continuous crossed homomorphisms on the profinite integers is the
size of the finite discrete coefficient group. -/
theorem card_zHatCrossedHom : Nat.card (CrossedHom A) = Nat.card A :=
  Nat.card_congr (zHatCrossedHomEquiv A hA)

end JannsenWingberg
