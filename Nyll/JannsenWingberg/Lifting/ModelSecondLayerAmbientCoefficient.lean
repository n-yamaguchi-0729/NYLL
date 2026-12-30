/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Lifting.LowerQCentral
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerAmbientKernel
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.ProCGroups.ProP.FrattiniPowers
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.End

/-! # The actual ambient coefficient action on the same second-model kernel -/

public section

namespace JannsenWingberg

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

/-- On the same ambient second-to-first extension, the actual kernel coefficient
is the action already supplied by conjugation of every original ambient element.
The selected first quotient, kernel equivalence, and arbitrary extension section
are all retained. -/
theorem integralSecondLayerAmbientKernel_coefficient_action
    (Q : ℕ+) {G T V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group T] [TopologicalSpace T] [Group V] [TopologicalSpace V]
    (π : G →ₜ* T) (J : OpenNormalSubgroup T) (D₁ D₂ : OpenNormalSubgroup G) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* V),
    let B := q₂.toMonoidHom.ker
    ∀ (ιC : X ⧸ N →ₜ* G ⧸ D₂.toSubgroup),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (qAmbient : G ⧸ D₂.toSubgroup →ₜ* G ⧸ D₁.toSubgroup),
      qAmbient.comp (quotientProj D₂) = quotientProj D₁ →
    ∀ (eB : B ≃* qAmbient.toMonoidHom.ker), (∀ b, (eB b).val = ιC b.val) →
    ∀ (hcB : IsMulCommutative B) (σ : (T ⧸ J.toSubgroup) → B → B),
      (∀ (g : G) (b : B),
        (σ (quotientProj J (π g)) b).val = secondLayerAmbientConjugation Q π J g b.val) →
    let : IsMulCommutative qAmbient.toMonoidHom.ker := eB.isMulCommutative.mp hcB
    ∀ (s : (G ⧸ D₁.toSubgroup) → G ⧸ D₂.toSubgroup)
      (hs : ∀ z, qAmbient (s z) = z) (g : G) (b : B),
      (AbelianExtension.coefficient qAmbient s hs).ρ (quotientProj D₁ g)
          (Additive.ofMul (eB b)) =
        Additive.ofMul (eB (σ (quotientProj J (π g)) b)) := by
  intro X N instNormal j q₂ B ιC hRep qAmbient hTransition eB heB hcB σ hσ
    instComm s hs g b
  have hAg : qAmbient (quotientProj D₂ g) = quotientProj D₁ g :=
    DFunLike.congr_fun hTransition g
  have hConj : MulAut.conjNormal (quotientProj D₂ g) (eB b) =
      eB (σ (quotientProj J (π g)) b) := by
    apply Subtype.ext
    calc
      (MulAut.conjNormal (quotientProj D₂ g) (eB b)).val =
          MulAut.conj (quotientProj D₂ g) (ιC b.val) := by
        rw [MulAut.conjNormal_apply, MulAut.conj_apply, heB]
      _ = ιC (secondLayerAmbientConjugation Q π J g b.val) :=
        (integralSecondLayerAmbientEmbedding_conjugation Q π J D₂ ιC hRep g b.val).symm
      _ = ιC (σ (quotientProj J (π g)) b).val := congrArg ιC (hσ g b).symm
      _ = (eB (σ (quotientProj J (π g)) b)).val := (heB _).symm
  have hAction := AbelianExtension.coefficient_action qAmbient s hs (quotientProj D₂ g)
    (Additive.ofMul (eB b))
  exact (congrArg (fun z => (AbelianExtension.coefficient qAmbient s hs).ρ z
    (Additive.ofMul (eB b))) hAg.symm).trans
      (hAction.trans (congrArg Additive.ofMul hConj))

/-- Pulling the same ambient coefficient back along the actual marked first map
gives the original finite tame action. The representative of that first image is
used only to evaluate the existing coefficient formula; neither the kernel nor
its action or the selected quotient map is reconstructed. -/
theorem integralSecondLayerAmbientKernel_pullbackCoefficient_action
    (Q : ℕ+) {G T V A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group T] [TopologicalSpace T] [Group V] [TopologicalSpace V]
    [Group A] [TopologicalSpace A]
    (π : G →ₜ* T) (πA : A →ₜ* T) (J : OpenNormalSubgroup T)
    (D₁ D₂ : OpenNormalSubgroup G)
    (κ₁ : G ⧸ D₁.toSubgroup →ₜ* T ⧸ J.toSubgroup)
    (hκ₁ : κ₁.comp (quotientProj D₁) = (quotientProj J).comp π)
    (φ : A →ₜ* G ⧸ D₁.toSubgroup)
    (hOver : κ₁.comp φ = (quotientProj J).comp πA) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* V),
      let B := q₂.toMonoidHom.ker
      ∀ (ιC : X ⧸ N →ₜ* G ⧸ D₂.toSubgroup),
        ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      ∀ (qAmbient : G ⧸ D₂.toSubgroup →ₜ* G ⧸ D₁.toSubgroup),
        qAmbient.comp (quotientProj D₂) = quotientProj D₁ →
      ∀ (eB : B ≃* qAmbient.toMonoidHom.ker), (∀ b, (eB b).val = ιC b.val) →
      ∀ (hcB : IsMulCommutative B) (σ : (T ⧸ J.toSubgroup) → B → B),
        (∀ (g : G) (b : B),
          (σ (quotientProj J (π g)) b).val = secondLayerAmbientConjugation Q π J g b.val) →
      let : IsMulCommutative qAmbient.toMonoidHom.ker := eB.isMulCommutative.mp hcB
      ∀ (s : (G ⧸ D₁.toSubgroup) → G ⧸ D₂.toSubgroup)
        (hs : ∀ z, qAmbient (s z) = z) (a : A) (b : B),
        (TopRep.res φ.toMonoidHom (AbelianExtension.coefficient qAmbient s hs)).ρ a
            (Additive.ofMul (eB b)) =
          Additive.ofMul (eB (σ (quotientProj J (πA a)) b)) := by
  intro X N instNormal j q₂ B ιC hRep qAmbient hTransition eB heB hcB σ hσ
    instComm s hs a b
  obtain ⟨g, hg⟩ := ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective D₁ (φ a)
  have hTame : quotientProj J (π g) = quotientProj J (πA a) :=
    (DFunLike.congr_fun hκ₁ g).symm.trans
      ((congrArg κ₁ hg).trans (DFunLike.congr_fun hOver a))
  have hAction := integralSecondLayerAmbientKernel_coefficient_action
    Q π J D₁ D₂ q₂ ιC hRep qAmbient hTransition eB heB hcB σ hσ s hs g b
  change (AbelianExtension.coefficient qAmbient s hs).ρ (φ a) (Additive.ofMul (eB b)) = _
  exact (congrArg (fun z => (AbelianExtension.coefficient qAmbient s hs).ρ z
    (Additive.ofMul (eB b))) hg).symm.trans
      (hAction.trans (congrArg (fun δ => Additive.ofMul (eB (σ δ b))) hTame))

end JannsenWingberg

namespace JannsenWingberg.Model

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

/-- The actual ambient extension coefficient has the retained tame action on
the same second-layer kernel. The action is used only through its original
values on the group, so the caller's linear representation and module are not
reconstructed. The chosen extension section may be arbitrary. -/
theorem modelSecondLayerAmbientKernel_coefficient_action
    {V : Type*} [Group V] [TopologicalSpace V] [Finite V]
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h)) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p X →
    ∀ (q₂ : X ⧸ N →ₜ* V), q₂.comp j = r →
    let B := q₂.toMonoidHom.ker
    ∀ (ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup)),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (qAmbient : (Carrier p h ⧸ D₂.toSubgroup) →ₜ* (Carrier p h ⧸ D₁.toSubgroup)),
      qAmbient.comp (quotientProj D₂) = quotientProj D₁ →
    ∀ (eB : B ≃* qAmbient.toMonoidHom.ker), (∀ b, (eB b).val = ιC b.val) →
    ∀ (hcB : IsMulCommutative B)
      (σ : (TamePresentation.Carrier p ⧸ J.toSubgroup) → B → B),
      (∀ (t : TamePresentation.Carrier p) (b : B),
        (σ (quotientProj J t) b).val = secondLayerTameConjugation p h J t b.val) →
    let : IsMulCommutative qAmbient.toMonoidHom.ker := eB.isMulCommutative.mp hcB
    ∀ (s : (Carrier p h ⧸ D₁.toSubgroup) → (Carrier p h ⧸ D₂.toSubgroup))
      (hs : ∀ z, qAmbient (s z) = z) (g : Carrier p h) (b : B),
      (AbelianExtension.coefficient qAmbient s hs).ρ (quotientProj D₁ g)
          (Additive.ofMul (eB b)) =
        Additive.ofMul (eB (σ (quotientProj J (tameProjection p h g)) b)) := by
  intro X N inst j r hr hKer q₂ hqr B ιC hRep qAmbient hTransition eB heB hcB σ hσ
    instComm s hs g b
  obtain ⟨_, _, _, hCentral, _⟩ :=
    secondLayerQuotient_properties p h J r hr hKer q₂ hqr
  have hAg : qAmbient (quotientProj D₂ g) = quotientProj D₁ g :=
    DFunLike.congr_fun hTransition g
  have hConj : MulAut.conjNormal (quotientProj D₂ g) (eB b) =
      eB (σ (quotientProj J (tameProjection p h g)) b) := by
    apply Subtype.ext
    calc
      (MulAut.conjNormal (quotientProj D₂ g) (eB b)).val =
          MulAut.conj (quotientProj D₂ g) (ιC b.val) := by
        rw [MulAut.conjNormal_apply, MulAut.conj_apply, heB]
      _ = ιC (secondLayerTameConjugation p h J (tameProjection p h g) b.val) :=
        modelSecondLayerAmbientEmbedding_conjugation_of_mem_center p h J D₂ ιC hRep
          g b.val (hCentral b.property)
      _ = ιC (σ (quotientProj J (tameProjection p h g)) b).val :=
        congrArg ιC (hσ (tameProjection p h g) b).symm
      _ = (eB (σ (quotientProj J (tameProjection p h g)) b)).val := (heB _).symm
  have hAction := AbelianExtension.coefficient_action qAmbient s hs (quotientProj D₂ g)
    (Additive.ofMul (eB b))
  exact (congrArg (fun z => (AbelianExtension.coefficient qAmbient s hs).ρ z
    (Additive.ofMul (eB b))) hAg.symm).trans
      (hAction.trans (congrArg Additive.ofMul hConj))

end JannsenWingberg.Model
