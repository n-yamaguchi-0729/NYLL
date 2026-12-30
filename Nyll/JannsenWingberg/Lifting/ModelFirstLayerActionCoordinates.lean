/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction
public import Nyll.JannsenWingberg.Lifting.ModelScalarTarget
public import Nyll.JannsenWingberg.Lifting.ModelScalarCoordinates
public import Nyll.JannsenWingberg.Lifting.ModelMarkedScalarRestriction

public import Nyll.JannsenWingberg.Lifting.ModelScalarExteriorBasis
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RepresentationTheory.Basic

public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Mathlib.RepresentationTheory.Intertwining

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor
public import Nyll.JannsenWingberg.FiniteAlgebra.FreeRepresentationDual
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedH1Representation
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.Lifting.FiniteScalarCentralLift
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Ring.Units

/-! # Tame conjugation in the scalar and regular first coordinates -/

public section

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime]

/-- A central tame kernel fixes the unramified scalar coordinate. Conjugation
multiplies the cyclotomic coordinate by the reduced character and right-translates
the regular coordinates. The degree-cover centrality theorem supplies this hypothesis. -/
theorem scalarTargetReduction_tame_conj_of_central
    {S Δ : Type*} [Group S] [Group Δ]
    (q : S →* Δ) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    (hCentral : q.ker ≤ Subgroup.center S)
    (t : S) (x : (scalarRegularTargetProjection p q β).ker) :
    let z := scalarTargetReduction p q β eC x
    scalarTargetReduction p q β eC
      (MulAut.conjNormal (SemidirectProduct.inr t) x) =
      (z.1, Multiplicative.ofAdd
        (modPSquareReduction p (β (q t) : ZMod (p ^ 2)) * z.2.toAdd.1,
          fun i => z.2.toAdd.2 (i * q t))) := by
  intro z
  let : Module (ZMod (p ^ 2)) (ZMod p) := regularPrimeSquareModule p
  let y := scalarRegularKernelEquiv p q β x
  let w := scalarTargetKernelCoordinates p q β eC x
  have hFixed : MulAut.conjNormal t y.1 = y.1 := by
    apply Subtype.ext
    change t * y.1.val * t⁻¹ = y.1.val
    rw [Subgroup.mem_center_iff.mp (hCentral y.1.property) t, mul_inv_cancel_right]
  have hConj := scalarRegularKernelEquiv_tame_conj p q β t x
  have hCoordinates : scalarTargetKernelCoordinates p q β eC
      (MulAut.conjNormal (SemidirectProduct.inr t) x) =
      (w.1, multiplicativeLinearAction (scalarRegularAction p q β) t w.2) := by
    change (eC.symm ((scalarRegularKernelEquiv p q β
      (MulAut.conjNormal (SemidirectProduct.inr t) x)).1),
      (scalarRegularKernelEquiv p q β
        (MulAut.conjNormal (SemidirectProduct.inr t) x)).2) =
      (eC.symm y.1, multiplicativeLinearAction (scalarRegularAction p q β) t y.2)
    rw [hConj, hFixed]
  change scalarCoordinateReduction p Δ
    (scalarTargetKernelCoordinates p q β eC
      (MulAut.conjNormal (SemidirectProduct.inr t) x)) = _
  rw [hCoordinates]
  apply Prod.ext
  · rfl
  · apply Multiplicative.toAdd.injective
    apply Prod.ext
    · change modPSquareReduction p ((β (q t) : ZMod (p ^ 2)) * w.2.toAdd.1) =
        modPSquareReduction p (β (q t) : ZMod (p ^ 2)) *
          modPSquareReduction p w.2.toAdd.1
      exact map_mul (modPSquareReduction p) _ _
    · rfl

/-- The actual degree cover supplies the centrality needed by the first-coordinate
conjugation calculation; no centrality assumption is added for this target. -/
theorem scalarTargetReduction_degreeCover_tame_conj
    {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    (κ : TamePresentation.Carrier p →ₜ* Δ) {n : ℕ} (hn : 0 < n)
    (β : Δ →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃*
      (TamePresentation.degreeCoverProjection κ hn).toMonoidHom.ker)
    (t : TamePresentation.DegreeCover κ hn)
    (x : (scalarRegularTargetProjection p
      (TamePresentation.degreeCoverProjection κ hn).toMonoidHom β).ker) :
    let q := (TamePresentation.degreeCoverProjection κ hn).toMonoidHom
    let z := scalarTargetReduction p q β eC x
    scalarTargetReduction p q β eC
      (MulAut.conjNormal (SemidirectProduct.inr t) x) =
      (z.1, Multiplicative.ofAdd
        (modPSquareReduction p (β (q t) : ZMod (p ^ 2)) * z.2.toAdd.1,
          fun i => z.2.toAdd.2 (i * q t))) := by
  intro q z
  have hCentral : q.ker ≤ Subgroup.center (TamePresentation.DegreeCover κ hn) := by
    intro a ha
    apply Subgroup.mem_center_iff.mpr
    intro t
    exact (degreeCoverKernel_commute p κ hn ⟨a, ha⟩ t).eq.symm
  exact scalarTargetReduction_tame_conj_of_central p q β eC hCentral t x

/-- The original model scalar marking identifies tame conjugation on every first
coordinate, including both scalar lines. The centrality input is supplied for the
actual degree cover by `degreeCoverKernel_commute`. -/
theorem markedScalarFirstMap_tame_conj
    (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    {S : Type*} [Group S]
    (q : S →* TamePresentation.Carrier p ⧸ J.toSubgroup)
    (β : (TamePresentation.Carrier p ⧸ J.toSubgroup) →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    (hCentral : q.ker ≤ Subgroup.center S)
    [TopologicalSpace (ScalarRegularTarget p q β)]
    [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (η : TamePresentation.Carrier p →* S)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right =
      ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (tameProjection p h x))
    (hSec : ∀ t, Φ (tameSection p h t) = SemidirectProduct.inr (η t))
    (hη : ∀ t, q (η t) = ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)
    (t : TamePresentation.Carrier p)
    (x : (markedPreimage (tameProjection p h) J).toSubgroup) :
    let z := markedScalarFirstMap p h J q β eC Φ hΦ x
    markedScalarFirstMap p h J q β eC Φ hΦ
      (MulAut.conjNormal (tameSection p h t) x) =
      (z.1, Multiplicative.ofAdd
        (modPSquareReduction p
          (β (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) : ZMod (p ^ 2)) *
            z.2.toAdd.1,
          fun i => z.2.toAdd.2
            (i * ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t))) := by
  intro z
  let X := (markedPreimage (tameProjection p h) J).toSubgroup
  let W := (scalarRegularTargetProjection p q β).ker
  let f (u : X) : W := ⟨Φ u.val, (hΦ u.val).trans
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr u.property)⟩
  have hConj : f (MulAut.conjNormal (tameSection p h t) x) =
      MulAut.conjNormal (SemidirectProduct.inr (η t)) (f x) := by
    apply Subtype.ext
    change Φ (tameSection p h t * x.val * (tameSection p h t)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hSec]
    rfl
  change scalarTargetReduction p q β eC
    (f (MulAut.conjNormal (tameSection p h t) x)) = _
  rw [hConj]
  have hReduction :=
    scalarTargetReduction_tame_conj_of_central p q β eC hCentral (η t) (f x)
  exact hReduction.trans (congrArg
    (fun δ : TamePresentation.Carrier p ⧸ J.toSubgroup =>
      (z.1, Multiplicative.ofAdd
        (modPSquareReduction p (β δ : ZMod (p ^ 2)) * z.2.toAdd.1,
          fun i => z.2.toAdd.2 (i * δ)))) (hη t))

/-- The indexed first layer has the same linear coordinates as the two scalar lines
and the regular functions. This uses the already constructed multiplicative charts. -/
@[expose] noncomputable def scalarIndexedCoordinatesLinearEquiv
    {Δ : Type*} {d : ℕ} (ν : Fin d ≃ Option (Option Δ)) :
    (Fin d → ZMod p) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × (Δ → ZMod p)) :=
  let μ := (scalarFirstCoordinatesPi p ν).symm.trans (scalarFirstCoordinatesTuples p Δ)
  let μA : (Fin d → ZMod p) ≃+ ((ZMod p × ZMod p) × (Δ → ZMod p)) := μ.toAdditive
  LinearEquiv.ofBijective (μA.toAddMonoidHom.toZModLinearMap p) μA.bijective

/-- The linear chart reads precisely the original scalar and regular entries. -/
theorem scalarIndexedCoordinatesLinearEquiv_apply
    {Δ : Type*} {d : ℕ} (ν : Fin d ≃ Option (Option Δ))
    (x : ScalarFirstCoordinates p Δ) :
    scalarIndexedCoordinatesLinearEquiv p ν (scalarFirstCoordinatesPi p ν x).toAdd =
      ((x.1.toAdd, x.2.toAdd.1), x.2.toAdd.2) := by
  change ((scalarFirstCoordinatesTuples p Δ)
    ((scalarFirstCoordinatesPi p ν).symm (scalarFirstCoordinatesPi p ν x))).toAdd = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The two scalar first coordinates carry the trivial and reduced cyclotomic actions. -/
@[expose] noncomputable def scalarCoordinatesRepresentation
    {Δ : Type*} [Group Δ] (β : Δ →* (ZMod (p ^ 2))ˣ) :
    Representation (ZMod p) Δ (ZMod p × ZMod p) :=
  (Representation.trivial (ZMod p) Δ (ZMod p)).prod
    ((Algebra.lsmul (ZMod p) (ZMod p) (ZMod p)).toMonoidHom.comp
      ((modPSquareReduction p).toMonoidHom.comp
        ((Units.coeHom (ZMod (p ^ 2))).comp β)))

/-- Evaluation of the two scalar actions. -/
theorem scalarCoordinatesRepresentation_apply
    {Δ : Type*} [Group Δ] (β : Δ →* (ZMod (p ^ 2))ˣ)
    (δ : Δ) (x : ZMod p × ZMod p) :
    scalarCoordinatesRepresentation p β δ x =
      (x.1, modPSquareReduction p (β δ : ZMod (p ^ 2)) * x.2) := rfl

/-- Use the existing right-translation automorphisms as a representation on regular
first coordinates. -/
@[expose] def regularCoordinatesRepresentation (Δ : Type*) [Group Δ] :
    Representation (ZMod p) Δ (Δ → ZMod p) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom
    (R := ZMod p) (M := Δ → ZMod p)).comp
      (characterRightTranslationAction (R := ZMod p) (Δ := Δ))

/-- Evaluation is right translation by the original tame element. -/
theorem regularCoordinatesRepresentation_apply
    (Δ : Type*) [Group Δ] (δ : Δ) (x : Δ → ZMod p) (i : Δ) :
    regularCoordinatesRepresentation p Δ δ x i = x (i * δ) := rfl

/-- The scalar projection in tuple coordinates is exactly the ordered pair of
marked indexed coordinates. -/
theorem scalarIndexedCoordinatesLinearEquiv_scalar
    {Δ : Type*} {d : ℕ} (ν : Fin d ≃ Option (Option Δ)) (v : Fin d → ZMod p) :
    (scalarIndexedCoordinatesLinearEquiv p ν v).1 =
      (v (ν.symm none), v (ν.symm (some none))) := by
  let x := (scalarFirstCoordinatesPi p ν).symm (Multiplicative.ofAdd v)
  have hx : (scalarFirstCoordinatesPi p ν x).toAdd = v :=
    congrArg Multiplicative.toAdd ((scalarFirstCoordinatesPi p ν).apply_symm_apply
      (Multiplicative.ofAdd v))
  have hL : scalarIndexedCoordinatesLinearEquiv p ν v =
      ((x.1.toAdd, x.2.toAdd.1), x.2.toAdd.2) :=
    (congrArg (scalarIndexedCoordinatesLinearEquiv p ν) hx).symm.trans
      (scalarIndexedCoordinatesLinearEquiv_apply p ν x)
  have h₀ : (scalarFirstCoordinatesPi p ν x).toAdd (ν.symm none) = x.1.toAdd := by
    rw [scalarFirstCoordinatesPi_apply, ν.apply_symm_apply, Option.elim_none]
  have h₁ : (scalarFirstCoordinatesPi p ν x).toAdd (ν.symm (some none)) = x.2.toAdd.1 := by
    rw [scalarFirstCoordinatesPi_apply, ν.apply_symm_apply, Option.elim_some, Option.elim_none]
  exact (congrArg Prod.fst hL).trans
    (Prod.ext (h₀.symm.trans (congrFun hx (ν.symm none)))
      (h₁.symm.trans (congrFun hx (ν.symm (some none)))))

/-- The tame action already constructed on the same first quotient is the scalar
and regular representation in its actual marked coordinates. The proof uses the
original tame-section conjugation on representatives of the same second quotient. -/
theorem exists_modelFirstCoordinateEquiv
    (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    {d : ℕ} (ν : Fin d ≃ Option (Option (TamePresentation.Carrier p ⧸ J.toSubgroup)))
    {S : Type*} [Group S]
    (q : S →* TamePresentation.Carrier p ⧸ J.toSubgroup)
    (β : (TamePresentation.Carrier p ⧸ J.toSubgroup) →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    (hCentral : q.ker ≤ Subgroup.center S)
    [TopologicalSpace (ScalarRegularTarget p q β)]
    [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (η : TamePresentation.Carrier p →* S)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right =
      ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (tameProjection p h x))
    (hSec : ∀ t, Φ (tameSection p h t) = SemidirectProduct.inr (η t))
    (hη : ∀ t, q (η t) = ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* Multiplicative (Fin d → ZMod p)),
      Function.Surjective r →
      ∀ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → ZMod p)), q₂.comp j = r →
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν (scalarTargetReduction p q β eC
        ⟨Φ x.val, (hΦ x.val).trans
          (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property)⟩)) →
      ∀ (ρ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup)
        (Fin d → ZMod p)),
      (∀ (t : TamePresentation.Carrier p) (c : X ⧸ N),
        (ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun (q₂ c).toAdd =
          (q₂ (secondLayerTameConjugation p h J t c)).toAdd) →
      ∃ e : ρ.Equiv ((scalarCoordinatesRepresentation p β).prod
        (regularCoordinatesRepresentation p (TamePresentation.Carrier p ⧸ J.toSubgroup))),
        e.toLinearEquiv = scalarIndexedCoordinatesLinearEquiv p ν := by
  intro X N inst j r hr q₂ hqr hrFormula ρ hρ
  let L := scalarIndexedCoordinatesLinearEquiv p ν
  let F := markedScalarFirstMap p h J q β eC Φ hΦ
  let ρF := (scalarCoordinatesRepresentation p β).prod
    (regularCoordinatesRepresentation p (TamePresentation.Carrier p ⧸ J.toSubgroup))
  have hRep (x : X) : q₂ (j x) = r x := DFunLike.congr_fun hqr x
  have hChart (x : X) : L (r x).toAdd =
      (((F x).1.toAdd, (F x).2.toAdd.1), (F x).2.toAdd.2) := by
    have hMap := markedScalarFirstMap_apply p h J q β eC Φ hΦ x
    have hRaw : r x = scalarFirstCoordinatesPi p ν (F x) :=
      (hrFormula x).trans (congrArg (scalarFirstCoordinatesPi p ν) hMap).symm
    exact (congrArg (fun v : Multiplicative (Fin d → ZMod p) => L v.toAdd) hRaw).trans
      (scalarIndexedCoordinatesLinearEquiv_apply p ν (F x))
  have hIntertwining (δ : TamePresentation.Carrier p ⧸ J.toSubgroup) :
      L.toLinearMap.comp (ρ δ) = (ρF δ).comp L.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨t, rfl⟩ := ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J δ
    obtain ⟨x, hx⟩ := hr (Multiplicative.ofAdd v)
    have hv : (r x).toAdd = v := congrArg Multiplicative.toAdd hx
    have hAction :
        (ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun (r x).toAdd =
          (r (MulAut.conjNormal (tameSection p h t) x)).toAdd := by
      calc
        (ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun (r x).toAdd =
            (ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun (q₂ (j x)).toAdd :=
          congrArg (fun y : Multiplicative (Fin d → ZMod p) =>
            (ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun y.toAdd)
              (hRep x).symm
        _ = (q₂ (secondLayerTameConjugation p h J t (j x))).toAdd := hρ t (j x)
        _ = (r (MulAut.conjNormal (tameSection p h t) x)).toAdd :=
          congrArg Multiplicative.toAdd
            ((congrArg q₂ (secondLayerTameConjugation_apply_mk p h J t x)).trans
              (hRep (MulAut.conjNormal (tameSection p h t) x)))
    have hConj := markedScalarFirstMap_tame_conj p h J q β eC hCentral Φ η
      hΦ hSec hη t x
    have hTuple :
        (((F (MulAut.conjNormal (tameSection p h t) x)).1.toAdd,
          (F (MulAut.conjNormal (tameSection p h t) x)).2.toAdd.1),
          (F (MulAut.conjNormal (tameSection p h t) x)).2.toAdd.2) =
        ρF (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)
          (((F x).1.toAdd, (F x).2.toAdd.1), (F x).2.toAdd.2) :=
      congrArg (fun z : ScalarFirstCoordinates p
        (TamePresentation.Carrier p ⧸ J.toSubgroup) =>
          ((z.1.toAdd, z.2.toAdd.1), z.2.toAdd.2)) hConj
    change L ((ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun v) =
      ρF (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) (L v)
    rw [← hv]
    exact (congrArg L hAction).trans
      ((hChart (MulAut.conjNormal (tameSection p h t) x)).trans
        (hTuple.trans (congrArg
          (ρF (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)) (hChart x).symm)))
  exact ⟨Representation.Equiv.mk L hIntertwining, rfl⟩

open scoped MonoidAlgebra

/-- Inverting the coefficient index identifies the actual right-translation
representation with the left regular representation of the group algebra. -/
theorem exists_regularCoordinatesRepresentationEquiv
    (Δ : Type*) [Group Δ] [Finite Δ] :
    ∃ e : (Representation.leftRegular (ZMod p) Δ).Equiv
        (regularCoordinatesRepresentation p Δ),
      ∀ (a : (ZMod p)[Δ]) (i : Δ), e a i = a.coeff i⁻¹ := by
  let c : (ZMod p)[Δ] ≃ₗ[ZMod p] (Δ → ZMod p) :=
    (MonoidAlgebra.coeffLinearEquiv (ZMod p)).trans
      (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) Δ)
  let L := c.trans (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (Equiv.inv Δ))
  have hL (a : (ZMod p)[Δ]) (i : Δ) : L a i = a.coeff i⁻¹ := rfl
  have hIntertwining (δ : Δ) :
      L.toLinearMap.comp ((Representation.leftRegular (ZMod p) Δ) δ) =
        (regularCoordinatesRepresentation p Δ δ).comp L.toLinearMap := by
    apply LinearMap.ext
    intro a
    funext i
    change L ((Representation.leftRegular (ZMod p) Δ) δ a) i =
      L a (i * δ)
    rw [hL, hL, Representation.coeff_ofMulAction, mul_inv_rev]
    rfl
  exact ⟨Representation.Equiv.mk L hIntertwining, hL⟩

/-- The regular summand of the actual first-coordinate representation is projective
over the full finite tame group algebra, including when its order is divisible by p. -/
theorem projective_regularCoordinatesRepresentation
    (Δ : Type*) [Group Δ] [Finite Δ] :
    Module.Projective (ZMod p)[Δ] (regularCoordinatesRepresentation p Δ).asModule := by
  let : Module.Projective (ZMod p)[Δ]
      (Representation.leftRegular (ZMod p) Δ).asModule :=
    Module.Projective.of_equiv
      (Representation.ofMulActionSelfAsModuleEquiv (k := ZMod p) (G := Δ)).symm
  obtain ⟨e, _⟩ := exists_regularCoordinatesRepresentationEquiv p Δ
  exact projective_of_intertwining_retract
    e.symm.toIntertwiningMap e.toIntertwiningMap e.apply_symm_apply

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)
open scoped MonoidAlgebra

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "sectionT" => tameSection p f n depth g β a b
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The duality retained by the original first quotient identifies its two
scalar coordinate characters with the original unramified and cyclotomic
marked characters. This uses only their marked basis values and gives the
actual scalar coordinates of the same quotient map on every element. -/
theorem integralFirstLayer_markedScalarCharacters
    {d : ℕ} (κ : Fin d ≃ Option (Option (Fin n × Δ)))
    (reps : Δ → T) (u : X) (x : Fin (n + 1) → X)
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    (r : X →ₜ* Multiplicative (Fin d → R))
    (hU : r u = finiteClassTwoBasis (κ.symm none))
    (hX₀ : r (x 0) = finiteClassTwoBasis (κ.symm (some none)))
    (hXi : ∀ (i : Fin n) (δ : Δ),
      r (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)) =
        finiteClassTwoBasis (κ.symm (some (some (i, δ)))))
    (C : Module.Dual R (Fin d → R) ≃ₗ[R] H)
    (hC : ∀ (l : Module.Dual R (Fin d → R)) (z : X),
      C l (Additive.ofMul z) = l (r z).toAdd) :
    C (LinearMap.proj (κ.symm none)) = E.symm (1, 0, 0) ∧
      C (LinearMap.proj (κ.symm (some none))) = E.symm (0, 1, 0) ∧
      ∀ z : X, ((r z).toAdd (κ.symm none), (r z).toAdd (κ.symm (some none))) =
        (E.symm (1, 0, 0) (Additive.ofMul z), E.symm (0, 1, 0) (Additive.ofMul z)) := by
  classical
  have h₀₁ : κ.symm none ≠ κ.symm (some none) := by
    intro h
    cases κ.symm.injective h
  have h₀i (i : Fin n) (δ : Δ) :
      κ.symm none ≠ κ.symm (some (some (i, δ))) := by
    intro h
    cases κ.symm.injective h
  have h₁i (i : Fin n) (δ : Δ) :
      κ.symm (some none) ≠ κ.symm (some (some (i, δ))) := by
    intro h
    cases Option.some.inj (κ.symm.injective h)
  have hC₀ : C (LinearMap.proj (κ.symm none)) = E.symm (1, 0, 0) := by
    apply E.injective
    rw [E.apply_symm_apply, hEval]
    apply Prod.ext
    · rw [hC, hU]
      exact Pi.single_eq_same _ _
    · apply Prod.ext
      · dsimp only
        rw [hC, hX₀]
        exact Pi.single_eq_of_ne h₀₁ _
      · funext i δ
        dsimp only
        rw [hC, hXi]
        exact Pi.single_eq_of_ne (h₀i i δ) _
  have hC₁ : C (LinearMap.proj (κ.symm (some none))) = E.symm (0, 1, 0) := by
    apply E.injective
    rw [E.apply_symm_apply, hEval]
    apply Prod.ext
    · rw [hC, hU]
      exact Pi.single_eq_of_ne h₀₁.symm _
    · apply Prod.ext
      · dsimp only
        rw [hC, hX₀]
        exact Pi.single_eq_same _ _
      · funext i δ
        dsimp only
        rw [hC, hXi]
        exact Pi.single_eq_of_ne (h₁i i δ) _
  refine ⟨hC₀, hC₁, fun z => ?_⟩
  apply Prod.ext
  · exact (hC (LinearMap.proj (κ.symm none)) z).symm.trans
      (congrArg (fun c : H => c (Additive.ofMul z)) hC₀)
  · exact (hC (LinearMap.proj (κ.symm (some none))) z).symm.trans
      (congrArg (fun c : H => c (Additive.ofMul z)) hC₁)

/-- The literal relation used by the canonical second-layer presentation has
coefficient `-1` at the ordered scalar pair `(0, 1)`, hence a unit coefficient.
The calculation retains the original first map, its duality and character chart,
and the trace normalized on those same two marked characters. -/
theorem integralSecondLayer_relation_scalarCoefficient
    {m : ℕ} (ε : Fin m ≃ Fin n × Δ)
    (reps : Δ → T) (u : X) (x : Fin (n + 1) → X)
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    (r : X →ₜ* Multiplicative (Fin (m + 2) → R))
    (hU : r u = finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm none))
    (hX₀ : r (x 0) =
      finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm (some none)))
    (hXi : ∀ (i : Fin n) (δ : Δ),
      r (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)) =
        finiteClassTwoBasis
          ((Model.scalarFirstCoordinatesIndex ε).symm (some (some (i, δ)))))
    (C : Module.Dual R (Fin (m + 2) → R) ≃ₗ[R] H)
    (hC : ∀ (l : Module.Dual R (Fin (m + 2) → R)) (z : X),
      C l (Additive.ofMul z) = l (r z).toAdd)
    (tr : ClassFieldTower.Cohomology.continuousCohomologyZModPLifted
      (p ^ depth) X 2 →ₗ[R] R)
    (hNorm : tr (ClassFieldTower.Cohomology.continuousH1CupClassLifted
      (p := p ^ depth) (G := X) (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let P := Subtype (fun t : Fin (m + 2) × Fin (m + 2) => Prod.fst t < Prod.snd t)
    let chars (j : Fin (m + 2)) :=
      ClassFieldTower.Cohomology.continuousH1ZModRestriction (p := p ^ depth) r
        (finiteCoordinateCharacter j)
    let v : (Fin (m + 2) ⊕ P) → R :=
      Sum.elim (fun j => tr (integralBockstein Q (chars j)))
        (fun t => tr (ClassFieldTower.Cohomology.continuousH1CupClassLifted
          (p := p ^ depth) (G := X) (chars t.val.1) (chars t.val.2)))
    v (Sum.inr ⟨((0 : Fin (m + 2)), 1), Fin.zero_lt_one⟩) = -1 ∧
      IsUnit (v (Sum.inr ⟨((0 : Fin (m + 2)), 1), Fin.zero_lt_one⟩)) := by
  intro Q P chars v
  let κ : Fin (m + 2) ≃ Option (Option (Fin n × Δ)) :=
    Model.scalarFirstCoordinatesIndex ε
  have hκ₀ : κ.symm none = 0 :=
    κ.symm_apply_eq.mpr (Model.scalarFirstCoordinatesIndex_zero ε).symm
  have hκ₁ : κ.symm (some none) = 1 :=
    κ.symm_apply_eq.mpr (Model.scalarFirstCoordinatesIndex_one ε).symm
  obtain ⟨hC₀, hC₁, _⟩ := integralFirstLayer_markedScalarCharacters
    p f n depth hf g β a b J κ reps u x E hEval r hU hX₀ hXi C hC
  rw [hκ₀] at hC₀
  rw [hκ₁] at hC₁
  have hChars (j : Fin (m + 2)) : chars j = C (LinearMap.proj j) := by
    apply ContinuousAddMonoidHom.ext
    intro z
    change chars j (Additive.ofMul z.toMul) =
      C (LinearMap.proj j) (Additive.ofMul z.toMul)
    rw [hC]
    exact
      (ClassFieldTower.Cohomology.continuousH1ZModRestriction_apply
        (p := p ^ depth) r (finiteCoordinateCharacter j)
        (Additive.ofMul z.toMul)).trans
          (finiteCoordinateCharacter_apply j (Additive.ofMul (r z.toMul)))
  have hCoeff : v (Sum.inr ⟨((0 : Fin (m + 2)), 1), Fin.zero_lt_one⟩) = -1 := by
    change tr (ClassFieldTower.Cohomology.continuousH1CupClassLifted
      (p := p ^ depth) (G := X) (chars 0) (chars 1)) = -1
    rw [hChars 0, hChars 1, hC₀, hC₁]
    exact hNorm
  refine ⟨hCoeff, ?_⟩
  rw [hCoeff]
  exact isUnit_neg_one

/-- Dualizing the original integral character chart identifies the actual first
quotient action, as supplied by conjugation on the same second quotient. The two
scalar coordinates are the original marked entries and all `Fin n` regular
copies form the dual of the native free representation, hence a projective
module over the full finite tame group algebra. -/
theorem exists_integral_modelFirstCoordinateEquiv (hp : 2 < p) [Finite Δ]
    {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (u : X) (x : Fin (n + 1) → X)
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hu : u.val = sectionT
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    {d : ℕ} (κ : Fin d ≃ Option (Option (Fin n × Δ))) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let N := (LowerQCentral.term (G := X) (p ^ depth) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* Multiplicative (Fin d → R)), Function.Surjective r →
      r u = finiteClassTwoBasis (κ.symm none) →
      r (x 0) = finiteClassTwoBasis (κ.symm (some none)) →
      (∀ (i : Fin n) (δ : Δ),
        r (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)) =
          finiteClassTwoBasis (κ.symm (some (some (i, δ))))) →
      ∀ (C : Module.Dual R (Fin d → R) ≃ₗ[R] H),
      (∀ (l : Module.Dual R (Fin d → R)) (z : X),
        C l (Additive.ofMul z) = l (r z).toAdd) →
      ∀ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → R)), q₂.comp j = r →
      ∀ (ρ : Representation R Δ (Fin d → R)),
      (∀ (t : Carrier p f n depth g β a b) (z : X ⧸ N),
        ρ (quotientProj J (π t)) (q₂ z).toAdd =
          (q₂ (secondLayerAmbientConjugation Q π J t z)).toAdd) →
      ∀ (τ : Representation R Δ R), (∀ γ z, τ γ z = (χ γ : R) * z) →
      ∃ e : ρ.Equiv (((Representation.trivial R Δ R).prod τ).prod
          (Representation.free R Δ (Fin n)).dual),
        Module.Projective R[Δ] (Representation.free R Δ (Fin n)).dual.asModule ∧
        ∀ v, (e v).1 = (v (κ.symm none), v (κ.symm (some none))) := by
  classical
  intro Q N instNormal j r hr hU hX₀ hXi C hC q₂ hq ρ hρ τ hτ
  let : NeZero (p ^ depth) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : Module.Finite R (Fin d → R) := Module.Finite.of_finite
  let ρH : Representation R Δ H := sectionConjugationH1 (p ^ depth) π sectionT
    (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup
  let ev : (Fin d → R) ≃ₗ[R] Module.Dual R H :=
    (Module.evalEquiv R (Fin d → R)).trans C.dualMap.symm
  have hev (z : X) (c : H) : ev (r z).toAdd c = c (Additive.ofMul z) := by
    change C.symm c (r z).toAdd = c (Additive.ofMul z)
    exact (hC (C.symm c) z).symm.trans
      (congrArg (fun v : H => v (Additive.ofMul z)) (C.apply_symm_apply c))
  have hRep (z : X) : q₂ (j z) = r z := DFunLike.congr_fun hq z
  have hAction (t : T) (z : X) :
      ρ (quotientProj J t) (r z).toAdd =
        (r (MulAut.conjNormal (sectionT t) z)).toAdd := by
    have hs : π (sectionT t) = t :=
      DFunLike.congr_fun (tameProjection_comp_tameSection p f n depth g β a b hf) t
    calc
      ρ (quotientProj J t) (r z).toAdd =
          ρ (quotientProj J t) (q₂ (j z)).toAdd :=
        congrArg (fun w : Multiplicative (Fin d → R) =>
          ρ (quotientProj J t) w.toAdd) (hRep z).symm
      _ = (q₂ (secondLayerAmbientConjugation Q π J (sectionT t) (j z))).toAdd := by
        simpa only [hs] using hρ (sectionT t) (j z)
      _ = (r (MulAut.conjNormal (sectionT t) z)).toAdd :=
        congrArg Multiplicative.toAdd
          ((congrArg q₂ (secondLayerAmbientConjugation_apply_mk Q π J (sectionT t) z)).trans
            (hRep (MulAut.conjNormal (sectionT t) z)))
  let eEval : ρ.Equiv ρH.dual := Representation.Equiv.mk ev fun δ => by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro c
    obtain ⟨t, rfl⟩ := quotientProj_surjective J δ
    obtain ⟨z, hz⟩ := hr (Multiplicative.ofAdd v)
    have hv : (r z).toAdd = v := congrArg Multiplicative.toAdd hz
    change ev (ρ (quotientProj J t) v) c = ev v (ρH (quotientProj J t)⁻¹ c)
    rw [← hv, hAction, hev, hev]
    have h := sectionConjugationH1_apply (p ^ depth) π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup t⁻¹ c z
    rw [inv_inv] at h
    change (ρH (quotientProj J t⁻¹) c) (Additive.ofMul z) = _ at h
    rw [map_inv] at h
    exact h.symm
  let τInv : Representation R Δ R :=
    (Algebra.lsmul R R R).toMonoidHom.comp ((Units.coeHom R).comp χ⁻¹)
  obtain ⟨eH, heH⟩ := exists_integral_modelMarkedH1Representation
    p f n depth hf g β a b J hp hM m hJ reps hReps χ hχσ hχτ hβ
      u x E hu hx hEval τInv (fun _ _ => rfl)
  let triv := Representation.trivial R Δ R
  let F := Representation.free R Δ (Fin n)
  let d₀ : triv.dual.Equiv triv := Representation.dualScalarEquiv triv triv (fun _ => (1 : R))
    (fun _ z => (one_mul z).symm) (fun _ z => (one_mul z).symm)
  let d₁ : τInv.dual.Equiv τ := Representation.dualScalarEquiv τInv τ
    (fun δ => (↑((χ δ)⁻¹) : R)) (fun _ _ => rfl) (fun δ z => by
      rw [hτ]
      rw [map_inv, inv_inv])
  let dPlane : (triv.prod τInv).dual.Equiv (triv.prod τ) :=
    (Representation.dualProdEquiv triv τInv).symm.trans (d₀.prodCongr d₁)
  let e : ρ.Equiv ((triv.prod τ).prod F.dual) := eEval.trans
    (eH.dual.trans ((Representation.dualProdEquiv (triv.prod τInv) F).symm.trans
      (dPlane.prodCongr (Representation.Equiv.refl F.dual))))
  have hProjective : Module.Projective R[Δ] F.dual.asModule := by
    let : Module.Free R[Δ] F.asModule := Representation.free_asModule_free R Δ (Fin n)
    let : Module.Projective R[Δ] F.asModule := inferInstance
    let dF := Representation.freeEquivDual R Δ (Fin n)
    exact projective_of_intertwining_retract
      dF.symm.toIntertwiningMap dF.toIntertwiningMap dF.apply_symm_apply
  obtain ⟨hC₀, hC₁, _⟩ := integralFirstLayer_markedScalarCharacters
    p f n depth hf g β a b J κ reps u x E hEval r hU hX₀ hXi C hC
  have heH₀ : eH.toLinearEquiv ((1, 0), 0) = C (LinearMap.proj (κ.symm none)) := by
    have h := heH ((1, 0), 0)
    change eH.toLinearEquiv ((1, 0), 0) = E.symm (1, 0, 0) at h
    exact h.trans hC₀.symm
  have heH₁ : eH.toLinearEquiv ((0, 1), 0) = C (LinearMap.proj (κ.symm (some none))) := by
    have h := heH ((0, 1), 0)
    change eH.toLinearEquiv ((0, 1), 0) = E.symm (0, 1, 0) at h
    exact h.trans hC₁.symm
  refine ⟨e, hProjective, fun v => ?_⟩
  have hPair : (e v).1 = (ev v (eH.toLinearEquiv ((1, 0), 0)),
      ev v (eH.toLinearEquiv ((0, 1), 0))) := by
    let lPlane : Module.Dual R (R × R) := (eH.dual (ev v)).comp
      (LinearMap.inl R (R × R) (Fin n →₀ R[Δ]))
    have h₀ : d₀.toLinearEquiv (lPlane.comp (LinearMap.inl R R R)) =
        ev v (eH.toLinearEquiv ((1, 0), 0)) := by
      exact (Representation.dualScalarEquiv_apply triv triv (fun _ => (1 : R))
        (fun _ z => (one_mul z).symm) (fun _ z => (one_mul z).symm)
        (lPlane.comp (LinearMap.inl R R R))).trans
          (Representation.Equiv.dual_apply eH (ev v) ((1, 0), 0))
    have h₁ : d₁.toLinearEquiv (lPlane.comp (LinearMap.inr R R R)) =
        ev v (eH.toLinearEquiv ((0, 1), 0)) := by
      exact (Representation.dualScalarEquiv_apply τInv τ
        (fun δ => (↑((χ δ)⁻¹) : R)) (fun _ _ => rfl) (fun δ z => by
          rw [hτ]
          rw [map_inv, inv_inv])
        (lPlane.comp (LinearMap.inr R R R))).trans
          (Representation.Equiv.dual_apply eH (ev v) ((0, 1), 0))
    simp only [e, dPlane, eEval, Representation.Equiv.trans_apply,
      Representation.Equiv.prodCongr, Representation.Equiv.mk_apply,
      LinearEquiv.prodCongr_apply, Representation.Equiv.toLinearEquiv_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.dualProdEquiv_symm_apply]
    exact Prod.ext h₀ h₁
  rw [hPair, heH₀, heH₁]
  change (C.symm (C (LinearMap.proj (κ.symm none))) v,
    C.symm (C (LinearMap.proj (κ.symm (some none)))) v) = _
  rw [C.symm_apply_apply, C.symm_apply_apply]
  rfl

end JannsenWingberg.FiniteExtensionModel
