/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Lifting.ClassTwoQuotient
public import Nyll.JannsenWingberg.Lifting.SecondLayerFiniteness
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Nyll.JannsenWingberg.Lifting.LowerQCentral
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.GroupTheory.Conjugation
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.End

/-! # Ambient conjugation and the marked tame action on the second quotient -/

public section

namespace JannsenWingberg

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type v} [Group T] [TopologicalSpace T]
variable (Q : ℕ+) (π : G →ₜ* T) (J : OpenNormalSubgroup T)

/-- The ambient group acts by conjugation on the same second closed quotient
of the marked preimage at exponent `Q`. No section of the marking is chosen. -/
@[expose] noncomputable def secondLayerAmbientConjugation :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    G →* MulAut (X ⧸ N) := by
  intro X N inst
  have hN : N.TopologicallyCharacteristic :=
    Subgroup.TopologicallyCharacteristic.topologicalClosure inferInstance
  refine
    { toFun := fun t => hN.quotientMulEquiv
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv X t)
      map_one' := ?_
      map_mul' := ?_ }
  · apply MulEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    simp only [Subgroup.TopologicallyCharacteristic.quotientMulEquiv_mk,
      ProCGroups.Subgroup.conjNormalContinuousMulEquiv_apply, map_one, MulAut.one_apply]
  · intro t u
    apply MulEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    simp only [MulAut.mul_apply,
      Subgroup.TopologicallyCharacteristic.quotientMulEquiv_mk]
    apply congrArg (QuotientGroup.mk' N)
    change MulAut.conjNormal (t * u) x =
      MulAut.conjNormal t (MulAut.conjNormal u x)
    rw [map_mul, MulAut.mul_apply]

/-- Ambient conjugation on the second quotient uses the original group representatives. -/
theorem secondLayerAmbientConjugation_apply_mk (t : G) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∀ x : X,
      secondLayerAmbientConjugation Q π J t (QuotientGroup.mk' N x) =
        QuotientGroup.mk' N (MulAut.conjNormal t x) := by
  intro X N inst x
  rfl

/-- An ambient element of the marked preimage acts by the inner automorphism
of its own image in the same second quotient. -/
theorem secondLayerAmbientConjugation_inner_of_mem
    (t : G) (ht : t ∈ (markedPreimage π J).toSubgroup) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∃ z : X ⧸ N, secondLayerAmbientConjugation Q π J t = MulAut.conj z := by
  intro X N inst
  let x : X := ⟨t, ht⟩
  let j := QuotientGroup.mk' N
  refine ⟨j x, ?_⟩
  apply MulEquiv.ext
  intro z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
  calc
    secondLayerAmbientConjugation Q π J t (j y) =
        j (MulAut.conjNormal t y) :=
      secondLayerAmbientConjugation_apply_mk Q π J t y
    _ = j (x * y * x⁻¹) := congrArg j (Subtype.ext rfl)
    _ = MulAut.conj (j x) (j y) := by
      rw [map_mul, map_mul, map_inv, MulAut.conj_apply]

/-- Every commutative quotient of the actual second layer kills conjugation
by an element of the marked preimage. -/
theorem secondLayerAmbientConjugation_map_of_mem
    {V : Type*} [CommGroup V]
    (t : G) (ht : t ∈ (markedPreimage π J).toSubgroup) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∀ (q : X ⧸ N →* V) (x : X ⧸ N),
      q (secondLayerAmbientConjugation Q π J t x) = q x := by
  intro X N inst q x
  obtain ⟨z, hConj⟩ := secondLayerAmbientConjugation_inner_of_mem Q π J t ht
  rw [hConj, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_comm (q z) (q x), mul_inv_cancel_right]

/-- The center of the actual second quotient is fixed by conjugation
by every element of the marked preimage. -/
theorem secondLayerAmbientConjugation_apply_of_mem_center
    (t : G) (ht : t ∈ (markedPreimage π J).toSubgroup) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∀ (x : X ⧸ N), x ∈ Subgroup.center (X ⧸ N) →
      secondLayerAmbientConjugation Q π J t x = x := by
  intro X N inst x hx
  obtain ⟨z, hConj⟩ := secondLayerAmbientConjugation_inner_of_mem Q π J t ht
  rw [hConj, MulAut.conj_apply, Subgroup.mem_center_iff.mp hx z, mul_inv_cancel_right]

/-- The second-to-first map occurring in the coordinate presentation has the
central exponent-`Q` kernel and discrete source of the canonical second quotient.
The identification uses its equation with the original first map on representatives. -/
theorem integralSecondLayerQuotient_properties
    {V : Type*} [Group V] [TopologicalSpace V] [Finite V] :
    let X := (markedPreimage π J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X →
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
      DiscreteTopology (X ⧸ N) ∧ Function.Surjective q ∧
      q.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) (X ⧸ N) ∧
      q.toMonoidHom.ker ≤ Subgroup.center (X ⧸ N) ∧
      ∀ x ∈ q.toMonoidHom.ker, x ^ (Q : ℕ) = 1 := by
  intro X r hr hKer N inst j q hqr
  obtain ⟨hDiscrete, q', hqr', hSurj, hCore, hCentral, hExponent⟩ :=
    exists_integralClassTwoQuotient Q r hr hKer
  have hEq : q = q' := by
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact (DFunLike.congr_fun hqr x).trans (DFunLike.congr_fun hqr' x).symm
  subst q'
  exact ⟨hDiscrete, hSurj, hCore, hCentral, hExponent⟩

/-- Ambient conjugation on the actual second-layer kernel descends through
the original surjection to the prescribed tame quotient. No section or kernel action
is supplied as additional data. -/
theorem exists_integralSecondLayerKernelTameAction (hπ : Function.Surjective π)
    {V : Type*} [Group V] [TopologicalSpace V] [Finite V] :
    let X := (markedPreimage π J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X →
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
    ∃ σ : (T ⧸ J.toSubgroup) →* MulAut q.toMonoidHom.ker,
      ∀ (t : G) (b : q.toMonoidHom.ker),
        (σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t)) b).val =
          secondLayerAmbientConjugation Q π J t b.val := by
  intro X r hr hKer N inst j q hqr
  obtain ⟨hDiscrete, _, hCore, hCentral, _⟩ :=
    integralSecondLayerQuotient_properties Q π J r hr hKer q hqr
  let : DiscreteTopology (X ⧸ N) := hDiscrete
  let K := q.toMonoidHom.ker
  have hK : K = LowerQCentral.term (G := X ⧸ N) (Q : ℕ) 1 := by
    change q.toMonoidHom.ker = _
    rw [hCore, ← lowerQCentral_first_closure,
      Subgroup.topologicalClosure_eq_self_of_discrete]
  let : K.Characteristic := by
    rw [hK]
    infer_instance
  let a : G →* MulAut K :=
    (MulAut.characteristic K).comp (secondLayerAmbientConjugation Q π J)
  have ha (t : G) (b : K) :
      (a t b).val = secondLayerAmbientConjugation Q π J t b.val := rfl
  let πJ : G →* T ⧸ J.toSubgroup :=
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J).toMonoidHom.comp π.toMonoidHom
  have hπJ : Function.Surjective πJ :=
    (QuotientGroup.mk'_surjective J.toSubgroup).comp hπ
  have hJ : πJ.ker ≤ a.ker := by
    intro t ht
    have hMarked : π t ∈ J.toSubgroup :=
      (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff (U := J)).mp
        (show ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t) = 1 from
          MonoidHom.mem_ker.mp ht)
    have hLevel : t ∈ (markedPreimage π J).toSubgroup := hMarked
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro b
    apply Subtype.ext
    change (a t b).val = b.val
    rw [ha]
    exact secondLayerAmbientConjugation_apply_of_mem_center Q π J t hLevel b.val
      (hCentral b.property)
  let D : {f : G →* MulAut K // πJ.ker ≤ f.ker} := ⟨a, hJ⟩
  let σ := πJ.liftOfSurjective hπJ D
  refine ⟨σ, fun t b => ?_⟩
  have hσ : σ (πJ t) = a t :=
    πJ.liftOfRightInverse_comp_apply (Function.surjInv hπJ)
      (Function.rightInverse_surjInv hπJ) D t
  change (σ (πJ t) b).val = secondLayerAmbientConjugation Q π J t b.val
  rw [hσ]
  exact ha t b

/-- Ambient conjugation descends to the same first quotient used in the
second-layer presentation, through the original surjection to the tame quotient. -/
theorem exists_integralSecondLayerFirstTameAction (hπ : Function.Surjective π)
    {V : Type*} [CommGroup V] [TopologicalSpace V] [Finite V] :
    let X := (markedPreimage π J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X →
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
    ∃ ρ : (T ⧸ J.toSubgroup) →* MulAut V,
      ∀ (t : G) (x : X ⧸ N),
        ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t)) (q x) =
          q (secondLayerAmbientConjugation Q π J t x) := by
  intro X r hr hKer N inst j q hqr
  obtain ⟨hDiscrete, hq, hCore, _, _⟩ :=
    integralSecondLayerQuotient_properties Q π J r hr hKer q hqr
  let : DiscreteTopology (X ⧸ N) := hDiscrete
  let K := q.toMonoidHom.ker
  have hK : K = LowerQCentral.term (G := X ⧸ N) (Q : ℕ) 1 := by
    change q.toMonoidHom.ker = _
    rw [hCore, ← lowerQCentral_first_closure,
      Subgroup.topologicalClosure_eq_self_of_discrete]
  have hKChar : K.Characteristic := by
    rw [hK]
    infer_instance
  let a₀ : G →* MulAut ((X ⧸ N) ⧸ K) :=
    { toFun := fun t => ProCGroups.Subgroup.Characteristic.quotientMulEquiv hKChar
        (secondLayerAmbientConjugation Q π J t)
      map_one' := by
        apply MulEquiv.ext
        intro z
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K z
        simp only [ProCGroups.Subgroup.Characteristic.quotientMulEquiv_mk,
          map_one, MulAut.one_apply]
      map_mul' := by
        intro t u
        apply MulEquiv.ext
        intro z
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K z
        simp only [MulAut.mul_apply, ProCGroups.Subgroup.Characteristic.quotientMulEquiv_mk,
          map_mul] }
  let e : ((X ⧸ N) ⧸ K) ≃* V :=
    QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq
  let a : G →* MulAut V := (MulAut.congr e).toMonoidHom.comp a₀
  have he (x : X ⧸ N) : e (QuotientGroup.mk' K x) = q x := rfl
  have ha (t : G) (x : X ⧸ N) :
      a t (q x) = q (secondLayerAmbientConjugation Q π J t x) := by
    change e (a₀ t (e.symm (q x))) = q (secondLayerAmbientConjugation Q π J t x)
    rw [← he x, e.symm_apply_apply]
    change e (ProCGroups.Subgroup.Characteristic.quotientMulEquiv hKChar
      (secondLayerAmbientConjugation Q π J t) (QuotientGroup.mk' K x)) = _
    rw [ProCGroups.Subgroup.Characteristic.quotientMulEquiv_mk]
    exact he _
  let πJ : G →* T ⧸ J.toSubgroup :=
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J).toMonoidHom.comp π.toMonoidHom
  have hπJ : Function.Surjective πJ :=
    (QuotientGroup.mk'_surjective J.toSubgroup).comp hπ
  have hJ : πJ.ker ≤ a.ker := by
    intro t ht
    have hMarked : π t ∈ J.toSubgroup :=
      (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff (U := J)).mp
        (show ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t) = 1 from
          MonoidHom.mem_ker.mp ht)
    have hLevel : t ∈ (markedPreimage π J).toSubgroup := hMarked
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro v
    obtain ⟨x, rfl⟩ := hq v
    change a t (q x) = q x
    rw [ha]
    exact secondLayerAmbientConjugation_map_of_mem Q π J t hLevel q.toMonoidHom x
  let D : {f : G →* MulAut V // πJ.ker ≤ f.ker} := ⟨a, hJ⟩
  let ρ := πJ.liftOfSurjective hπJ D
  refine ⟨ρ, fun t x => ?_⟩
  have hρ : ρ (πJ t) = a t :=
    πJ.liftOfRightInverse_comp_apply (Function.surjInv hπJ)
      (Function.rightInverse_surjInv hπJ) D t
  change ρ (πJ t) (q x) = q (secondLayerAmbientConjugation Q π J t x)
  rw [hρ]
  exact ha t x

end JannsenWingberg

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

/-- The original tame section acts by conjugation on the second closed quotient
of the actual tame preimage. The action is defined before choosing representatives
of the finite tame quotient. -/
@[expose] noncomputable def secondLayerTameConjugation :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    TamePresentation.Carrier p →* MulAut (X ⧸ N) := by
  intro X N inst
  exact (secondLayerAmbientConjugation ⟨p, (Fact.out : p.Prime).pos⟩
    (tameProjection p h) J).comp (tameSection p h).toMonoidHom

/-- Tame conjugation on the second model quotient is computed on the same
representatives as the original model conjugation. -/
theorem secondLayerTameConjugation_apply_mk (t : TamePresentation.Carrier p) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∀ x : X,
      secondLayerTameConjugation p h J t (QuotientGroup.mk' N x) =
        QuotientGroup.mk' N (MulAut.conjNormal (tameSection p h t) x) := by
  intro X N inst x
  rfl

/-- A tame element in the chosen level acts on the second quotient by an
inner automorphism, represented by its original tame-section element in the preimage. -/
theorem secondLayerTameConjugation_inner_of_mem
    (t : TamePresentation.Carrier p) (ht : t ∈ J.toSubgroup) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∃ z : X ⧸ N, secondLayerTameConjugation p h J t = MulAut.conj z := by
  intro X N inst
  have hLevel : tameSection p h t ∈ X := by
    change tameProjection p h (tameSection p h t) ∈ J.toSubgroup
    rw [show tameProjection p h (tameSection p h t) = t from
      DFunLike.congr_fun (tameProjection_comp_tameSection p h) t]
    exact ht
  exact secondLayerAmbientConjugation_inner_of_mem ⟨p, (Fact.out : p.Prime).pos⟩
    (tameProjection p h) J (tameSection p h t) hLevel

/-- Every commutative quotient of the actual second layer kills the action
of the chosen tame level. -/
theorem secondLayerTameConjugation_map_of_mem
    {V : Type*} [CommGroup V]
    (t : TamePresentation.Carrier p) (ht : t ∈ J.toSubgroup) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∀ (q : X ⧸ N →* V) (x : X ⧸ N),
      q (secondLayerTameConjugation p h J t x) = q x := by
  intro X N inst q x
  obtain ⟨z, hConj⟩ := secondLayerTameConjugation_inner_of_mem p h J t ht
  rw [hConj, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_comm (q z) (q x), mul_inv_cancel_right]

/-- The central kernel of the actual second layer is fixed by every tame
element in the chosen level. -/
theorem secondLayerTameConjugation_apply_of_mem_center
    (t : TamePresentation.Carrier p) (ht : t ∈ J.toSubgroup) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    ∀ (x : X ⧸ N), x ∈ Subgroup.center (X ⧸ N) →
      secondLayerTameConjugation p h J t x = x := by
  intro X N inst x hx
  obtain ⟨z, hConj⟩ := secondLayerTameConjugation_inner_of_mem p h J t ht
  rw [hConj, MulAut.conj_apply, Subgroup.mem_center_iff.mp hx z, mul_inv_cancel_right]

/-- The second-to-first map occurring in the coordinate presentation has the
central exponent-p kernel and discrete source of the canonical second quotient.
The identification uses its equation with the original first map on representatives. -/
theorem secondLayerQuotient_properties
    {V : Type*} [Group V] [TopologicalSpace V] [Finite V] :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p X →
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
      DiscreteTopology (X ⧸ N) ∧ Function.Surjective q ∧
      q.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p (X ⧸ N) ∧
      q.toMonoidHom.ker ≤ Subgroup.center (X ⧸ N) ∧
      ∀ x ∈ q.toMonoidHom.ker, x ^ p = 1 := by
  exact integralSecondLayerQuotient_properties ⟨p, (Fact.out : p.Prime).pos⟩
    (tameProjection p h) J

/-- Tame conjugation on the actual second-layer kernel descends to the prescribed
finite tame quotient. No kernel action is supplied as additional data. -/
theorem exists_secondLayerKernelTameAction
    {V : Type*} [Group V] [TopologicalSpace V] [Finite V] :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p X →
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
    ∃ σ : (TamePresentation.Carrier p ⧸ J.toSubgroup) →* MulAut q.toMonoidHom.ker,
      ∀ (t : TamePresentation.Carrier p) (b : q.toMonoidHom.ker),
        (σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) b).val =
          secondLayerTameConjugation p h J t b.val := by
  intro X r hr hKer N inst j q hqr
  obtain ⟨σ, hσ⟩ := exists_integralSecondLayerKernelTameAction
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J
    (tameProjection_surjective p h) r hr hKer q hqr
  refine ⟨σ, fun t b => ?_⟩
  have hSection : tameProjection p h (tameSection p h t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) t
  have hValue : (σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J
      (tameProjection p h (tameSection p h t))) b).val =
      secondLayerTameConjugation p h J t b.val := hσ (tameSection p h t) b
  rw [hSection] at hValue
  exact hValue

/-- Tame conjugation descends to the same first quotient used in the second-layer
presentation, through the prescribed finite tame quotient. -/
theorem exists_secondLayerFirstTameAction
    {V : Type*} [CommGroup V] [TopologicalSpace V] [Finite V] :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p X →
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
    ∃ ρ : (TamePresentation.Carrier p ⧸ J.toSubgroup) →* MulAut V,
      ∀ (t : TamePresentation.Carrier p) (x : X ⧸ N),
        ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) (q x) =
          q (secondLayerTameConjugation p h J t x) := by
  intro X r hr hKer N inst j q hqr
  obtain ⟨ρ, hρ⟩ := exists_integralSecondLayerFirstTameAction
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J
    (tameProjection_surjective p h) r hr hKer q hqr
  refine ⟨ρ, fun t x => ?_⟩
  have hSection : tameProjection p h (tameSection p h t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) t
  calc
    ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) (q x) =
        ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J
          (tameProjection p h (tameSection p h t))) (q x) := by rw [hSection]
    _ = q (secondLayerTameConjugation p h J t x) := hρ (tameSection p h t) x

end JannsenWingberg.Model
