/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelScalarAmbientReduction
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerPresentation
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerIndexedPowerMap
public import Nyll.JannsenWingberg.Lifting.ScalarAmbientKernel
public import Nyll.JannsenWingberg.Lifting.ScalarIndexedPowerProjection
public import Nyll.JannsenWingberg.FiniteAlgebra.PowerExteriorTransport
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RepresentationTheory.Intertwining

/-! # The actual scalar map on the second closed model quotient -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

/-- Restrict the actual ambient scalar factorization to the original second
quotient and its central kernel. The first map's genuine power-commutator kernel
supplies the kernel inclusion, without choosing new character coordinates. -/
theorem exists_integralSecondLayerScalarKernelMap
    (Q : ℕ+) {G T E V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group V] [TopologicalSpace V]
    (π : G →ₜ* T) (J : OpenNormalSubgroup T)
    (D₁ D₂ : OpenNormalSubgroup G)
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage π J).toSubgroup
      (closedPowerCommutator (Q : ℕ) X).map X.subtype)
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage π J).toSubgroup
      (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure.map X.subtype)
    (ρ : E →* T ⧸ J.toSubgroup) (Φ : G →ₜ* E)
    (hMark : ∀ z, ρ (Φ z) = quotientProj J (π z))
    (toScalar : G ⧸ D₂.toSubgroup →ₜ* E)
    (hTo : toScalar.comp (quotientProj D₂) = Φ)
    (red : E →ₜ* G ⧸ D₁.toSubgroup)
    (hFrom : red.comp Φ = quotientProj D₁)
    (eScalar : Multiplicative (ZMod (Q : ℕ) × ZMod (Q : ℕ)) ≃*
      red.toMonoidHom.ker) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* V), r.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) X →
      ∀ (q₂ : X ⧸ N →ₜ* V), q₂.comp j = r →
      ∃ (ΦC : X ⧸ N →ₜ* E)
        (aMul : q₂.toMonoidHom.ker →* Multiplicative (ZMod (Q : ℕ) × ZMod (Q : ℕ))),
        ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) ∧
        (∀ z, ΦC z ∈ ρ.ker) ∧
        ∀ b : q₂.toMonoidHom.ker, (eScalar (aMul b)).val = ΦC b.val := by
  intro X N instNormal j r hKer q₂ hqr
  let f : X →ₜ* G ⧸ D₂.toSubgroup :=
    (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X)
  have hN : N ≤ f.toMonoidHom.ker := by
    intro x hx
    change quotientProj D₂ x.val = 1
    apply quotientProj_eq_one_iff.mpr
    rw [hD₂]
    exact ⟨x, hx, rfl⟩
  let toAmbient : X ⧸ N →ₜ* G ⧸ D₂.toSubgroup :=
    ProCGroups.QuotientGroup.liftₜ N f hN
  let ΦC := toScalar.comp toAmbient
  have hComp : ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) := by
    apply ContinuousMonoidHom.ext
    intro x
    have hx : toAmbient (j x) = f x :=
      ProCGroups.QuotientGroup.liftₜ_apply_mk N f hN x
    change toScalar (toAmbient (j x)) = Φ x.val
    rw [hx]
    exact DFunLike.congr_fun hTo x.val
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective N
  have hRep (x : X) : ΦC (j x) = Φ x.val := DFunLike.congr_fun hComp x
  have hInto (z : X ⧸ N) : ΦC z ∈ ρ.ker := by
    obtain ⟨x, hx⟩ := hj z
    have hValue : ΦC z = Φ x.val := (congrArg ΦC hx).symm.trans (hRep x)
    change ρ (ΦC z) = 1
    rw [hValue]
    exact (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)
  have hMem (b : q₂.toMonoidHom.ker) : ΦC b.val ∈ red.toMonoidHom.ker := by
    obtain ⟨x, hx⟩ := hj b.val
    have hrx : r x = 1 :=
      (DFunLike.congr_fun hqr x).symm.trans
        ((congrArg q₂ hx).trans (MonoidHom.mem_ker.mp b.property))
    have hxKer : x ∈ closedPowerCommutator (Q : ℕ) X := by
      rw [← hKer]
      exact hrx
    have hxD : x.val ∈ D₁.toSubgroup := by
      rw [hD₁]
      exact ⟨x, hxKer, rfl⟩
    have hValue : ΦC b.val = Φ x.val := (congrArg ΦC hx).symm.trans (hRep x)
    change red (ΦC b.val) = 1
    rw [hValue]
    exact (DFunLike.congr_fun hFrom x.val).trans (quotientProj_eq_one_iff.mpr hxD)
  let fB : q₂.toMonoidHom.ker →* red.toMonoidHom.ker :=
    (ΦC.toMonoidHom.comp q₂.toMonoidHom.ker.subtype).codRestrict red.toMonoidHom.ker hMem
  let aMul := eScalar.symm.toMonoidHom.comp fB
  refine ⟨ΦC, aMul, hComp, hInto, ?_⟩
  intro b
  exact congrArg (fun z : red.toMonoidHom.ker => z.val)
    (eScalar.apply_symm_apply (fB b))

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)

/-- The actual ambient scalar factorization restricts to the second closed quotient
of the marked tame preimage, with the original scalar map on every representative. -/
theorem exists_modelSecondLayerScalarFactorization (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x,
      scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (closedPowerCommutator p X).map X.subtype)
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (LowerQCentral.term (G := X) p 2).topologicalClosure.map X.subtype) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ (ΦC : X ⧸ N →ₜ* ScalarRegularTarget p q β)
      (red : ScalarRegularTarget p q β →ₜ* (Carrier p h ⧸ D₁.toSubgroup)),
      ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) ∧
      Function.Surjective red ∧ red.comp Φ = quotientProj D₁ ∧
      red.toMonoidHom.ker ≤ (scalarRegularTargetProjection p q β).ker ∧
      ∀ y : (scalarRegularTargetProjection p q β).ker,
        red y.val = 1 ↔ scalarTargetReduction p q β eC y = 1 := by
  intro X N inst j
  obtain ⟨toScalar, red, _, hRed, hTo, hFrom, hLe, hKer⟩ :=
    exists_modelScalarAmbientFactorization p hp h J χ hχσ hχτ hh q β eC Φ hΦ hMark
      D₁ D₂ hD₁ hD₂
  let f : X →ₜ* (Carrier p h ⧸ D₂.toSubgroup) :=
    (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X)
  have hN : N ≤ f.toMonoidHom.ker := by
    intro x hx
    change quotientProj D₂ x.val = 1
    apply quotientProj_eq_one_iff.mpr
    rw [hD₂]
    exact ⟨x, hx, rfl⟩
  let toAmbient : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup) :=
    ProCGroups.QuotientGroup.liftₜ N f hN
  let ΦC := toScalar.comp toAmbient
  have hComp : ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) := by
    apply ContinuousMonoidHom.ext
    intro x
    have hx : toAmbient (j x) = f x :=
      ProCGroups.QuotientGroup.liftₜ_apply_mk N f hN x
    change toScalar (toAmbient (j x)) = Φ x.val
    rw [hx]
    exact DFunLike.congr_fun hTo x.val
  exact ⟨ΦC, red, hComp, hRed, hFrom, hLe, hKer⟩

/-- For the same first marking and second quotient, the actual scalar factorization
gives the two scalar coordinates on the kernel. The coordinate formula is the one
returned by `exists_modelSecondLayerPresentation`, and the scalar kernel equivalence
is constructed from the actual ambient reduction. -/
theorem exists_modelSecondLayerScalarKernelMap (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    {d : ℕ} (ν : Fin d ≃ Option (Option (T ⧸ J.toSubgroup)))
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x,
      scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (closedPowerCommutator p X).map X.subtype)
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (LowerQCentral.term (G := X) p 2).topologicalClosure.map X.subtype) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* Multiplicative (Fin d → ZMod p))
      (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → ZMod p)),
      q₂.comp j = r →
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν (scalarTargetReduction p q β eC
        ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩)) →
      ∃ (ΦC : X ⧸ N →ₜ* ScalarRegularTarget p q β)
        (red : ScalarRegularTarget p q β →ₜ* (Carrier p h ⧸ D₁.toSubgroup)),
        ∃ hLe : red.toMonoidHom.ker ≤ (scalarRegularTargetProjection p q β).ker,
          ∃ (eScalar : Multiplicative (ZMod p × ZMod p) ≃* red.toMonoidHom.ker)
            (aMul : q₂.toMonoidHom.ker →* Multiplicative (ZMod p × ZMod p)),
            ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) ∧
            Function.Surjective red ∧ red.comp Φ = quotientProj D₁ ∧
            (∀ c : X ⧸ N, ΦC c ∈ (scalarRegularTargetProjection p q β).ker) ∧
            (∀ a, scalarTargetKernelCoordinates p q β eC
              ⟨(eScalar a).val, hLe (eScalar a).property⟩ =
                (Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.1),
                  Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.2, 0))) ∧
            ∀ b : q₂.toMonoidHom.ker, (eScalar (aMul b)).val = ΦC b.val := by
  intro X N inst j r q₂ hqr hrFormula
  obtain ⟨ΦC, red, hComp, hRed, hFrom, hLe, hKer⟩ :=
    exists_modelSecondLayerScalarFactorization p hp h J χ hχσ hχτ hh q β eC Φ hΦ hMark
      D₁ D₂ hD₁ hD₂
  obtain ⟨eScalar, heScalar⟩ :=
    exists_scalarAmbientKernelEquiv p q β eC red.toMonoidHom hLe hKer
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective N
  have hRep (x : X) : ΦC (j x) = Φ x.val := DFunLike.congr_fun hComp x
  have hInto (c : X ⧸ N) : ΦC c ∈ (scalarRegularTargetProjection p q β).ker := by
    obtain ⟨x, hx⟩ := hj c
    have hValue : ΦC c = Φ x.val := (congrArg ΦC hx).symm.trans (hRep x)
    change scalarRegularTargetProjection p q β (ΦC c) = 1
    rw [hValue]
    exact (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)
  have hMem (b : q₂.toMonoidHom.ker) : ΦC b.val ∈ red.toMonoidHom.ker := by
    obtain ⟨x, hx⟩ := hj b.val
    have hqrX : q₂ (j x) = r x := DFunLike.congr_fun hqr x
    have hrx : r x = 1 :=
      hqrX.symm.trans ((congrArg q₂ hx).trans (MonoidHom.mem_ker.mp b.property))
    let y : (scalarRegularTargetProjection p q β).ker :=
      ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩
    have hReduction : scalarTargetReduction p q β eC y = 1 := by
      apply (scalarFirstCoordinatesPi p ν).injective
      exact (hrFormula x).symm.trans
        (hrx.trans (map_one (scalarFirstCoordinatesPi p ν)).symm)
    have hValue : ΦC b.val = Φ x.val := (congrArg ΦC hx).symm.trans (hRep x)
    change red (ΦC b.val) = 1
    exact (congrArg red hValue).trans ((hKer y).2 hReduction)
  let fB : q₂.toMonoidHom.ker →* red.toMonoidHom.ker :=
    (ΦC.toMonoidHom.comp q₂.toMonoidHom.ker.subtype).codRestrict red.toMonoidHom.ker hMem
  let aMul : q₂.toMonoidHom.ker →* Multiplicative (ZMod p × ZMod p) :=
    eScalar.symm.toMonoidHom.comp fB
  have hEval (b : q₂.toMonoidHom.ker) : (eScalar (aMul b)).val = ΦC b.val :=
    congrArg (fun z : red.toMonoidHom.ker => z.val) (eScalar.apply_symm_apply (fB b))
  exact ⟨ΦC, red, hLe, eScalar, aMul, hComp, hRed, hFrom, hInto, heScalar, hEval⟩

/-- The first-coordinate formula on representatives holds on the whole second
quotient, for the same scalar factorization and the same first quotient map. -/
theorem secondLayerScalarCoordinates_eq (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup T)
    {d : ℕ} (ν : Fin d ≃ Option (Option (T ⧸ J.toSubgroup)))
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker) [TopologicalSpace (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (hMark : ∀ x,
      scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x)) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* Multiplicative (Fin d → ZMod p))
      (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → ZMod p)),
      q₂.comp j = r →
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν (scalarTargetReduction p q β eC
        ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩)) →
      ∀ (ΦC : X ⧸ N →ₜ* ScalarRegularTarget p q β),
        ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
        ∀ (hInto : ∀ c : X ⧸ N, ΦC c ∈ (scalarRegularTargetProjection p q β).ker)
          (c : X ⧸ N),
          q₂ c = scalarFirstCoordinatesPi p ν
            (scalarTargetReduction p q β eC ⟨ΦC c, hInto c⟩) := by
  intro X N inst j r q₂ hqr hrFormula ΦC hComp hInto c
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective N
  obtain ⟨x, rfl⟩ := hj c
  have hValue : ΦC (j x) = Φ x.val := DFunLike.congr_fun hComp x
  have hClass : (⟨ΦC (j x), hInto (j x)⟩ : (scalarRegularTargetProjection p q β).ker) =
      ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ := Subtype.ext hValue
  have hReduction := congrArg (scalarTargetReduction p q β eC) hClass
  have hCoordinates := congrArg (scalarFirstCoordinatesPi p ν) hReduction
  exact (DFunLike.congr_fun hqr x).trans ((hrFormula x).trans hCoordinates.symm)

open scoped IsMulCommutative commutatorElement

/-- The actual second model layer has a scalar projection whose composite with
the actual equivariant power and exterior map is the ordered scalar projection
of the power coordinates. The kernel module and both maps are constructed on
the same second-to-first quotient. -/
theorem exists_modelSecondLayerScalarPowerProjection (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    {d : ℕ} (ν : Fin d ≃ Option (Option (T ⧸ J.toSubgroup)))
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x,
      scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (closedPowerCommutator p X).map X.subtype)
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (LowerQCentral.term (G := X) p 2).topologicalClosure.map X.subtype) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    let i₀ := ν.symm none
    let i₁ := ν.symm (some none)
    let l : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p :=
      (LinearMap.proj i₀).prod (LinearMap.proj i₁)
    ∀ (r : X →ₜ* Multiplicative (Fin d → ZMod p)),
      Function.Surjective r → r.toMonoidHom.ker = closedPowerCommutator p X →
      ∀ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → ZMod p)), q₂.comp j = r →
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν (scalarTargetReduction p q β eC
        ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩)) →
      let B := q₂.toMonoidHom.ker
      ∃ hc : IsMulCommutative B,
        let : IsMulCommutative B := hc
        ∃ hpB : ∀ b : B, b ^ p = 1,
          let : Module (ZMod p) (Additive B) :=
            AddCommGroup.zmodModule (fun x => hpB x.toMul)
          ∃ (ρ : Representation (ZMod p) (T ⧸ J.toSubgroup) (Fin d → ZMod p))
            (σ : Representation (ZMod p) (T ⧸ J.toSubgroup) (Additive B))
            (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
            (a : Additive B →ₗ[ZMod p] ZMod p × ZMod p),
            (∀ (t : T) (x : X ⧸ N),
              (ρ (quotientProj J t)).toFun (Additive.ofMul (q₂ x)) =
                Additive.ofMul (q₂ (secondLayerTameConjugation p h J t x))) ∧
            (∀ (t : T) (b : Additive B),
              ((σ (quotientProj J t)).toFun b).toMul.val =
                secondLayerTameConjugation p h J t b.toMul.val) ∧
            Function.Surjective θ.toLinearMap.toFun ∧
            (∀ x : X ⧸ N,
              (θ.toLinearMap.toFun (Additive.ofMul (q₂ x), 0)).toMul.val = x ^ p) ∧
            (∀ x y : X ⧸ N,
              (θ.toLinearMap.toFun (0, exteriorPower.ιMulti (ZMod p) 2
                ![Additive.ofMul (q₂ x), Additive.ofMul (q₂ y)])).toMul.val = ⁅x, y⁆) ∧
            a.comp θ.toLinearMap = l.comp
              (LinearMap.fst (ZMod p) (Fin d → ZMod p) (⋀[ZMod p]^2 (Fin d → ZMod p))) := by
  intro X N inst j i₀ i₁ l r hr hKer q₂ hqr hrFormula B
  have hOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  obtain ⟨hc, hPower⟩ :=
    exists_secondLayerIndexedPowerCommutatorMap p h J hOdd r hr hKer q₂ hqr
  refine ⟨hc, ?_⟩
  intro instComm
  obtain ⟨hpB, hPower⟩ := hPower
  refine ⟨hpB, ?_⟩
  intro instModule
  obtain ⟨ρ, σ, θ, hρ, hσ, hθ, hPow, hComm⟩ := hPower
  obtain ⟨ΦC, red, hLe, eScalar, aMul, hComp, _, _, hInto, heScalar, hEval⟩ :=
    exists_modelSecondLayerScalarKernelMap p hp h J χ hχσ hχτ hh ν q β eC Φ hΦ hMark
      D₁ D₂ hD₁ hD₂ r q₂ hqr hrFormula
  let a : Additive B →ₗ[ZMod p] ZMod p × ZMod p :=
    (MonoidHom.toAdditiveLeft aMul).toZModLinearMap p
  have hCoordinates (x : X ⧸ N) :
      q₂ x = scalarFirstCoordinatesPi p ν
        (scalarTargetReduction p q β eC ⟨ΦC x, hInto x⟩) :=
    secondLayerScalarCoordinates_eq p h J ν q β eC Φ hMark r q₂ hqr hrFormula
      ΦC hComp hInto x
  have hq₂ : Function.Surjective q₂ :=
    (secondLayerQuotient_properties p h J r hr hKer q₂ hqr).2.1
  have hProjection :=
    scalarPowerProjection_comp_indexedCoordinates p
      (C := X ⧸ N) (B := B)
      (S := S) (Δ := T ⧸ J.toSubgroup) (Q := Carrier p h ⧸ D₁.toSubgroup)
      ν q₂.toMonoidHom hq₂ B.subtype q β eC red.toMonoidHom hLe eScalar heScalar
      ΦC.toMonoidHom hInto aMul hEval hCoordinates θ.toLinearMap hPow hComm
  exact ⟨ρ, σ, θ, a, hρ, hσ, hθ, hPow, hComm, hProjection⟩

end JannsenWingberg.Model
