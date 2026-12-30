/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.LowerQCentral
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProP.FrattiniPowers
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Hom

/-! # The actual scalar map on the ambient second-layer coefficient

The scalar factorization and the embedding of the marked quotient agree on the
original representatives. Their reductions give the same ambient transition.
-/

public section

namespace JannsenWingberg

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type v} [Group T] [TopologicalSpace T]
variable (Q : ℕ+) (π : G →ₜ* T) (J : OpenNormalSubgroup T)

/-- The two scalar factorizations and the ambient transition are compared on the
same original representatives. No factor, embedding or reduction is reselected. -/
theorem integralSecondLayerScalarAmbient_comparison
    {S : Type*} [Group S] [TopologicalSpace S]
    (D₁ D₂ : OpenNormalSubgroup G)
    (Φ : G →ₜ* S)
    (toScalar : (G ⧸ D₂.toSubgroup) →ₜ* S)
    (red : S →ₜ* (G ⧸ D₁.toSubgroup))
    (qAmbient : (G ⧸ D₂.toSubgroup) →ₜ* (G ⧸ D₁.toSubgroup))
    (hTo : toScalar.comp (quotientProj D₂) = Φ)
    (hFrom : red.comp Φ = quotientProj D₁)
    (hTransition : qAmbient.comp (quotientProj D₂) = quotientProj D₁) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (ιC : X ⧸ N →ₜ* (G ⧸ D₂.toSubgroup)) (ΦC : X ⧸ N →ₜ* S),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      toScalar.comp ιC = ΦC ∧ red.comp toScalar = qAmbient := by
  intro X N inst j ιC ΦC hRep hComp
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective N
  constructor
  · apply ContinuousMonoidHom.ext
    intro c
    obtain ⟨x, rfl⟩ := hj c
    exact (congrArg toScalar (DFunLike.congr_fun hRep x)).trans
      ((DFunLike.congr_fun hTo x.val).trans (DFunLike.congr_fun hComp x).symm)
  · apply ContinuousMonoidHom.ext
    intro c
    obtain ⟨g, rfl⟩ := quotientProj_surjective D₂ c
    exact (congrArg red (DFunLike.congr_fun hTo g)).trans
      ((DFunLike.congr_fun hFrom g).trans (DFunLike.congr_fun hTransition g).symm)

open scoped IsMulCommutative

/-- The actual map of ambient extensions has the retained scalar coordinates
on the original second-layer kernel. The needed extension triangle is proved
from the original representative equations, and its proof is returned with
this coefficient-map formula. -/
theorem exists_integralSecondLayerScalarCoefficientMap_formula
    {S : Type u} [Group S] [TopologicalSpace S] [DiscreteTopology S]
    {V : Type*} [Group V] [TopologicalSpace V]
    (D₁ D₂ : OpenNormalSubgroup G)
    (Φ : G →ₜ* S)
    (toScalar : (G ⧸ D₂.toSubgroup) →ₜ* S)
    (red : S →ₜ* (G ⧸ D₁.toSubgroup))
    (qAmbient : (G ⧸ D₂.toSubgroup) →ₜ* (G ⧸ D₁.toSubgroup))
    (hTo : toScalar.comp (quotientProj D₂) = Φ)
    (hFrom : red.comp Φ = quotientProj D₁)
    (hTransition : qAmbient.comp (quotientProj D₂) = quotientProj D₁) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* V),
      let B := q₂.toMonoidHom.ker
      ∀ (ιC : X ⧸ N →ₜ* (G ⧸ D₂.toSubgroup)) (ΦC : X ⧸ N →ₜ* S),
        ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
        ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
        ∀ (eB : B ≃* qAmbient.toMonoidHom.ker),
          (∀ b : B, (eB b).val = ιC b.val) →
        ∀ (eScalar : Multiplicative (ZMod (Q : ℕ) × ZMod (Q : ℕ)) ≃* red.toMonoidHom.ker)
          (aMul : B →* Multiplicative (ZMod (Q : ℕ) × ZMod (Q : ℕ))),
          (∀ b : B, (eScalar (aMul b)).val = ΦC b.val) →
        ∀ (hcB : IsMulCommutative B),
          let : IsMulCommutative qAmbient.toMonoidHom.ker := eB.isMulCommutative.mp hcB
          let : IsMulCommutative red.toMonoidHom.ker := eScalar.isMulCommutative.mp inferInstance
          ∃ hf : ∀ z, red (toScalar z) = qAmbient z,
            ∀ (s : (G ⧸ D₁.toSubgroup) → (G ⧸ D₂.toSubgroup))
              (hs : ∀ z, qAmbient (s z) = z),
              let t := toScalar ∘ s
              let ht : ∀ z, red (t z) = z := fun z => (hf (s z)).trans (hs z)
              ∀ b : B,
                AbelianExtension.coefficientMap qAmbient s hs red t ht toScalar hf
                    (fun _ => rfl) (Additive.ofMul (eB b)) =
                  Additive.ofMul (eScalar (aMul b)) := by
  intro X N inst j q₂ B ιC ΦC hRep hComp eB heB eScalar aMul hEval hcB
    instAmbientComm instScalarComm
  have hCompare := integralSecondLayerScalarAmbient_comparison Q π J D₁ D₂ Φ toScalar
    red qAmbient hTo hFrom hTransition ιC ΦC hRep hComp
  have hf (z) : red (toScalar z) = qAmbient z := DFunLike.congr_fun hCompare.2 z
  refine ⟨hf, ?_⟩
  intro s hs t ht b
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (AbelianExtension.coefficientMap_apply_val qAmbient s hs red t ht toScalar hf
    (fun _ => rfl) (Additive.ofMul (eB b))).trans
      ((congrArg toScalar (heB b)).trans
        ((DFunLike.congr_fun hCompare.1 b.val).trans (hEval b).symm))

/-- The same first ambient model stage maps onto the prescribed finite tame
quotient. Its representative formula identifies the inverse image of the
kernel with the original marked preimage. -/
theorem exists_integralFirstAmbientTameQuotient
    (hπ : Function.Surjective π)
    (D₁ : OpenNormalSubgroup G)
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage π J).toSubgroup
      (ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X).map X.subtype) :
    ∃ κ : (G ⧸ D₁.toSubgroup) →ₜ*
        (T ⧸ J.toSubgroup),
      Function.Surjective κ ∧
      κ.comp (quotientProj D₁) = (quotientProj J).comp π ∧
      κ.toMonoidHom.ker.comap (quotientProj D₁).toMonoidHom =
        (markedPreimage π J).toSubgroup := by
  let X := (markedPreimage π J).toSubgroup
  let φ := (quotientProj J).comp π
  have hD : D₁.toSubgroup ≤ φ.toMonoidHom.ker := by
    intro g hg
    rw [hD₁] at hg
    obtain ⟨x, _, rfl⟩ := hg
    exact ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property
  let κ := ProCGroups.QuotientGroup.liftₜ D₁.toSubgroup φ hD
  have hEval (g : G) :
      κ (quotientProj D₁ g) = quotientProj J (π g) :=
    ProCGroups.QuotientGroup.liftₜ_apply_mk D₁.toSubgroup φ hD g
  have hSurj : Function.Surjective κ := by
    intro δ
    obtain ⟨g, hg⟩ :=
      ((quotientProj_surjective J).comp hπ) δ
    exact ⟨quotientProj D₁ g, (hEval g).trans hg⟩
  refine ⟨κ, hSurj, ContinuousMonoidHom.ext hEval, ?_⟩
  apply Subgroup.ext
  intro g
  change κ (quotientProj D₁ g) = 1 ↔ g ∈ X
  constructor
  · intro hg
    exact (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff (U := J)).mp
      ((hEval g).symm.trans hg)
  · intro hg
    exact (hEval g).trans
      (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr hg)

end JannsenWingberg

namespace JannsenWingberg.Model

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

/-- The two scalar factorizations and the ambient transition are compared on the
same original representatives. No factor, embedding or reduction is reselected. -/
theorem modelSecondLayerScalarAmbient_comparison
    {S : Type*} [Group S] [TopologicalSpace S]
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (Φ : Carrier p h →ₜ* S)
    (toScalar : (Carrier p h ⧸ D₂.toSubgroup) →ₜ* S)
    (red : S →ₜ* (Carrier p h ⧸ D₁.toSubgroup))
    (qAmbient : (Carrier p h ⧸ D₂.toSubgroup) →ₜ* (Carrier p h ⧸ D₁.toSubgroup))
    (hTo : toScalar.comp (quotientProj D₂) = Φ)
    (hFrom : red.comp Φ = quotientProj D₁)
    (hTransition : qAmbient.comp (quotientProj D₂) = quotientProj D₁) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup)) (ΦC : X ⧸ N →ₜ* S),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      toScalar.comp ιC = ΦC ∧ red.comp toScalar = qAmbient := by
  exact integralSecondLayerScalarAmbient_comparison
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J D₁ D₂ Φ toScalar
      red qAmbient hTo hFrom hTransition

open scoped IsMulCommutative

/-- The actual map of ambient extensions has the retained scalar coordinates
on the original second-layer kernel. The needed extension triangle is proved
from the original representative equations, and its proof is returned with
this coefficient-map formula. -/
theorem exists_modelSecondLayerScalarCoefficientMap_formula
    {S : Type} [Group S] [TopologicalSpace S] [DiscreteTopology S]
    {V : Type*} [Group V] [TopologicalSpace V]
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (Φ : Carrier p h →ₜ* S)
    (toScalar : (Carrier p h ⧸ D₂.toSubgroup) →ₜ* S)
    (red : S →ₜ* (Carrier p h ⧸ D₁.toSubgroup))
    (qAmbient : (Carrier p h ⧸ D₂.toSubgroup) →ₜ* (Carrier p h ⧸ D₁.toSubgroup))
    (hTo : toScalar.comp (quotientProj D₂) = Φ)
    (hFrom : red.comp Φ = quotientProj D₁)
    (hTransition : qAmbient.comp (quotientProj D₂) = quotientProj D₁) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* V),
      let B := q₂.toMonoidHom.ker
      ∀ (ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup)) (ΦC : X ⧸ N →ₜ* S),
        ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
        ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
        ∀ (eB : B ≃* qAmbient.toMonoidHom.ker),
          (∀ b : B, (eB b).val = ιC b.val) →
        ∀ (eScalar : Multiplicative (ZMod p × ZMod p) ≃* red.toMonoidHom.ker)
          (aMul : B →* Multiplicative (ZMod p × ZMod p)),
          (∀ b : B, (eScalar (aMul b)).val = ΦC b.val) →
        ∀ (hcB : IsMulCommutative B),
          let : IsMulCommutative qAmbient.toMonoidHom.ker := eB.isMulCommutative.mp hcB
          let : IsMulCommutative red.toMonoidHom.ker := eScalar.isMulCommutative.mp inferInstance
          ∃ hf : ∀ z, red (toScalar z) = qAmbient z,
            ∀ (s : (Carrier p h ⧸ D₁.toSubgroup) → (Carrier p h ⧸ D₂.toSubgroup))
              (hs : ∀ z, qAmbient (s z) = z),
              let t := toScalar ∘ s
              let ht : ∀ z, red (t z) = z := fun z => (hf (s z)).trans (hs z)
              ∀ b : B,
                AbelianExtension.coefficientMap qAmbient s hs red t ht toScalar hf
                    (fun _ => rfl) (Additive.ofMul (eB b)) =
                  Additive.ofMul (eScalar (aMul b)) := by
  exact exists_integralSecondLayerScalarCoefficientMap_formula
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J D₁ D₂ Φ toScalar
      red qAmbient hTo hFrom hTransition

/-- The same first ambient model stage maps onto the prescribed finite tame
quotient. Its representative formula identifies the inverse image of the
kernel with the original marked preimage. -/
theorem exists_modelFirstAmbientTameQuotient
    (D₁ : OpenNormalSubgroup (Carrier p h))
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (ClassFieldTower.ProP.closedPowerCommutator p X).map X.subtype) :
    ∃ κ : (Carrier p h ⧸ D₁.toSubgroup) →ₜ*
        (TamePresentation.Carrier p ⧸ J.toSubgroup),
      Function.Surjective κ ∧
      κ.comp (quotientProj D₁) = (quotientProj J).comp (tameProjection p h) ∧
      κ.toMonoidHom.ker.comap (quotientProj D₁).toMonoidHom =
        (markedPreimage (tameProjection p h) J).toSubgroup := by
  exact exists_integralFirstAmbientTameQuotient
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J (tameProjection_surjective p h) D₁ hD₁

end JannsenWingberg.Model
