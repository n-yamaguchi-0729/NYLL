/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Topology.Order

/-! # Discrete representations as integral coefficients

The representation keeps its original carrier, additive structure and action.
The integer coefficient structure is the canonical one on that additive group.
Equivariant additive maps are then read with the actual integer structures of
their supplied source and target topological representations.
-/

@[expose] public section

namespace JannsenWingberg

open CategoryTheory

universe u v w

section Representation

variable {R : Type v} [Ring R] {G : Type u} [Monoid G]
variable {V : Type w} [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [DiscreteTopology V]

/-- The original discrete action, regarded as an integral topological
representation on the same additive group. -/
def discreteIntegralTopRep (ρ : Representation R G V) : TopRep.{w} ℤ G :=
  TopRep.of <| ContRepresentation.ofMonoidHom
    { toFun := fun g =>
        { toLinearMap := (ρ g).toAddMonoidHom.toIntLinearMap
          cont := continuous_of_discreteTopology }
      map_one' := by
        apply ContinuousLinearMap.ext
        intro v
        change (ρ 1) v = v
        exact congrArg (fun f : Module.End R V => f v) (map_one ρ)
      map_mul' := fun g h => by
        apply ContinuousLinearMap.ext
        intro v
        change (ρ (g * h)) v = (ρ g) ((ρ h) v)
        exact congrArg (fun f : Module.End R V => f v) (map_mul ρ g h) }

/-- The integral coefficient uses the same pointwise action. -/
theorem discreteIntegralTopRep_action_apply
    (ρ : Representation R G V) (g : G) (v : V) :
    (discreteIntegralTopRep ρ).ρ g v = (ρ g) v := rfl

end Representation

section Morphism

variable {G : Type u} [Monoid G]

/-- An equivariant additive map out of a discrete integral coefficient is a
morphism of the supplied topological representations. Their integer module
values are retained when proving scalar compatibility. -/
def discreteTopRepHomOfAddHom {X Y : TopRep.{w} ℤ G} [DiscreteTopology X]
    (f : X →+ Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y := by
  let : Module ℤ X := X.hV2
  let : Module ℤ Y := Y.hV2
  exact TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap :=
            { toAddHom := f
              map_smul' := fun z x => by
                rw [RingHom.id_apply]
                exact (congrArg f (int_smul_eq_zsmul X.hV2 z x)).trans
                  ((f.map_zsmul z x).trans (int_smul_eq_zsmul Y.hV2 z (f x)).symm) }
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun g => ContinuousLinearMap.ext (hf g) }

/-- The integral coefficient morphism has the original additive-map values. -/
theorem discreteTopRepHomOfAddHom_apply
    {X Y : TopRep.{w} ℤ G} [DiscreteTopology X]
    (f : X →+ Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (x : X) :
    discreteTopRepHomOfAddHom f hf x = f x := rfl

end Morphism

section Splitting

universe uR uG uD uV

variable {R : Type uR} [Ring R] {G : Type uG} [Monoid G]
  {Δ : Type uD} [Monoid Δ]
  {B S K : Type uV} [AddCommGroup B] [Module R B]
  [AddCommGroup S] [Module R S] [AddCommGroup K] [Module R K]
  [TopologicalSpace K] [DiscreteTopology K]

/-- Transport a supplied equivariant splitting through the same additive
coordinate equivalences. The scalar coefficient action is derived from the
actual coefficient map and its section; it is not a comparison assumption. -/
theorem exists_discreteIntegralCoefficientSplit
    (κ : G →* Δ) (σ : Representation R Δ B) (τ : Representation R Δ S)
    (υ : Representation R Δ K)
    (a : σ.IntertwiningMap τ) (i : τ.IntertwiningMap σ)
    (c : σ.IntertwiningMap υ) (j : υ.IntertwiningMap σ)
    (hai : ∀ s : S, a (i s) = s)
    (hSplit : ∀ b : B, i (a b) + j (c b) = b)
    {X Y : TopRep.{uV} ℤ G} [DiscreteTopology X] [DiscreteTopology Y]
    (eB : B ≃+ X) (eS : S ≃+ Y)
    (hB : ∀ (g : G) (b : B), X.ρ g (eB b) = eB (σ (κ g) b))
    (m : X ⟶ Y) (hm : ∀ b : B, m (eB b) = eS (a b)) :
    let C := discreteIntegralTopRep (υ.comp κ)
    ∃ (iTop : Y ⟶ X) (cTop : X ⟶ C) (jTop : C ⟶ X),
      (∀ s : S, iTop (eS s) = eB (i s)) ∧
      (∀ b : B, cTop (eB b) = c b) ∧
      (∀ k : K, jTop k = eB (j k)) ∧
      m ≫ iTop + cTop ≫ jTop = 𝟙 X := by
  intro C
  let : DiscreteTopology C := (inferInstance : DiscreteTopology K)
  have hS (g : G) (s : S) : Y.ρ g (eS s) = eS (τ (κ g) s) := by
    have hmi : m (eB (i s)) = eS s := (hm (i s)).trans (congrArg eS (hai s))
    calc
      Y.ρ g (eS s) = Y.ρ g (m (eB (i s))) := congrArg (Y.ρ g) hmi.symm
      _ = m (X.ρ g (eB (i s))) := (TopRep.hom_comm_apply m g (eB (i s))).symm
      _ = m (eB (σ (κ g) (i s))) := congrArg m (hB g (i s))
      _ = eS (a (σ (κ g) (i s))) := hm (σ (κ g) (i s))
      _ = eS (τ (κ g) (a (i s))) :=
        congrArg eS (a.isIntertwining σ τ (κ g) (i s))
      _ = eS (τ (κ g) s) := congrArg (fun z : S => eS (τ (κ g) z)) (hai s)
  let iAdd : Y →+ X :=
    eB.toAddMonoidHom.comp (i.toLinearMap.toAddMonoidHom.comp eS.symm.toAddMonoidHom)
  have hi (g : G) (y : Y) : iAdd (Y.ρ g y) = X.ρ g (iAdd y) := by
    obtain ⟨s, rfl⟩ := eS.surjective y
    change eB (i (eS.symm (Y.ρ g (eS s)))) = X.ρ g (eB (i (eS.symm (eS s))))
    simp only [hS, eS.symm_apply_apply]
    exact (congrArg eB (i.isIntertwining τ σ (κ g) s)).trans (hB g (i s)).symm
  let cAdd : X →+ C := c.toLinearMap.toAddMonoidHom.comp eB.symm.toAddMonoidHom
  have hc (g : G) (x : X) : cAdd (X.ρ g x) = C.ρ g (cAdd x) := by
    obtain ⟨b, rfl⟩ := eB.surjective x
    change c (eB.symm (X.ρ g (eB b))) = υ (κ g) (c (eB.symm (eB b)))
    simp only [hB, eB.symm_apply_apply]
    exact c.isIntertwining σ υ (κ g) b
  let jAdd : C →+ X := eB.toAddMonoidHom.comp j.toLinearMap.toAddMonoidHom
  have hj (g : G) (k : C) : jAdd (C.ρ g k) = X.ρ g (jAdd k) := by
    change eB (j (υ (κ g) k)) = X.ρ g (eB (j k))
    exact (congrArg eB (j.isIntertwining υ σ (κ g) k)).trans (hB g (j k)).symm
  let iTop := discreteTopRepHomOfAddHom iAdd hi
  let cTop := discreteTopRepHomOfAddHom cAdd hc
  let jTop := discreteTopRepHomOfAddHom jAdd hj
  refine ⟨iTop, cTop, jTop, ?_, ?_, ?_, ?_⟩
  · intro s
    change eB (i (eS.symm (eS s))) = eB (i s)
    exact congrArg (fun z : S => eB (i z)) (eS.symm_apply_apply s)
  · intro b
    change c (eB.symm (eB b)) = c b
    exact congrArg c (eB.symm_apply_apply b)
  · intro k
    rfl
  · let : Module ℤ X := X.hV2
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext (π₁ := X.ρ) (π₂ := X.ρ)
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨b, rfl⟩ := eB.surjective x
    change eB (i (eS.symm (m (eB b)))) + eB (j (c (eB.symm (eB b)))) = eB b
    simp only [hm, eS.symm_apply_apply, eB.symm_apply_apply]
    exact (map_add eB (i (a b)) (j (c b))).symm.trans (congrArg eB (hSplit b))

end Splitting

end JannsenWingberg
