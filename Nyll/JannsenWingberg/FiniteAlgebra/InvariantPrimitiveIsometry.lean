/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Ideal
import Nyll.JannsenWingberg.FiniteAlgebra.AdjointCorrection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.FiniteGroupAlgebra.Augmentation.Abstract

/-! # Equivariant marked isometries of regular alternating forms -/

public section

open scoped BigOperators MonoidAlgebra

namespace ProCGroups.FiniteAlgebra

universe u v w z

/-- The existing free representation has its actual coefficient-function chart,
with left translation on the group coordinate and the supplied multiplicity. -/
theorem regularFunctionCoordinates
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {G : Type w} [Group G] [Finite G] {ι : Type*} [Finite ι]
    (ρ : Representation R G M) (e : (Representation.free R G ι).Equiv ρ) :
    ∃ c : (G → ι → R) ≃ₗ[R] M, ∀ (g : G) (f : G → ι → R),
      c (fun t => f (g⁻¹ * t)) = ρ g (c f) := by
  let a₀ : R[G] ≃ₗ[R] (G → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R G)
  let a : (ι →₀ R[G]) ≃ₗ[R] (G → ι → R) :=
    (((Finsupp.linearEquivFunOnFinite R R[G] ι).trans
      (LinearEquiv.piCongrRight fun _ : ι => a₀)).trans
      (LinearEquiv.curry R R ι G).symm).trans
      ((LinearEquiv.funCongrLeft R R (_root_.Equiv.prodComm G ι)).trans
        (LinearEquiv.curry R R G ι))
  have ha (x : ι →₀ R[G]) (t : G) (i : ι) : a x t i = (x i).coeff t := rfl
  have hPoint (g : G) (x : ι →₀ R[G]) (i : ι) :
      (Representation.free R G ι g x) i = Representation.leftRegular R G g (x i) := by
    have h : (FunLike.evalLinearMap R (ι →₀ R[G]) i).comp (Representation.free R G ι g) =
        (Representation.leftRegular R G g).comp (FunLike.evalLinearMap R (ι →₀ R[G]) i) := by
      apply Finsupp.lhom_ext
      intro j y
      change (Representation.free R G ι g (Finsupp.single j y)) i =
        Representation.leftRegular R G g (Finsupp.single j y i)
      rw [Representation.finsupp_single]
      by_cases hij : j = i
      · subst i
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' hij, Finsupp.single_eq_of_ne' hij, map_zero]
    exact DFunLike.congr_fun h x
  refine ⟨a.symm.trans e.toLinearEquiv, fun g f => ?_⟩
  have hShift : a.symm (fun t => f (g⁻¹ * t)) =
      Representation.free R G ι g (a.symm f) := by
    apply a.injective
    rw [a.apply_symm_apply]
    funext t i
    rw [ha, hPoint, Representation.coeff_ofMulAction, ← ha, a.apply_symm_apply]
    rfl
  change e (a.symm (fun t => f (g⁻¹ * t))) = ρ g (e (a.symm f))
  rw [hShift]
  exact DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) (a.symm f)

/-- A nonzero functional transforming by the pairing's character is represented in
the right argument of a perfect alternating pairing by a nonzero invariant vector. -/
theorem exists_invariant_vector_of_equivariant_functional
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {G : Type w} [Group G]
    (ρ : G →* Module.End R M) (η : G →* Rˣ) (b : M ≃ₗ[R] Module.Dual R M)
    (hb : b.toLinearMap.IsAlt)
    (hAction : ∀ g x y, b (ρ g x) (ρ g y) = (η g : R) * b x y)
    (β : Module.Dual R M) (hβ : β ≠ 0)
    (hβAction : ∀ g x, β (ρ g x) = (η g : R) * β x) :
    ∃ v : M, v ≠ 0 ∧ (∀ g, ρ g v = v) ∧ ∀ x, b x v = β x := by
  let v := b.symm (-β)
  have hvLeft : b v = -β := b.apply_symm_apply _
  have hSkew (x y : M) : -b x y = b y x := hb.neg x y
  have hvRight (x : M) : b x v = β x := by
    rw [← hSkew v x, hvLeft, LinearMap.neg_apply, neg_neg]
  refine ⟨v, ?_, ?_, hvRight⟩
  · intro hv
    apply hβ
    ext x
    rw [← hvRight x, hv, map_zero, LinearMap.zero_apply]
  · intro g
    apply b.injective
    ext x
    obtain ⟨y, rfl⟩ : ∃ y, ρ g y = x := by
      refine ⟨ρ g⁻¹ x, ?_⟩
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    change b (ρ g v) (ρ g y) = b v (ρ g y)
    rw [← hSkew (ρ g y) (ρ g v), ← hSkew (ρ g y) v,
      hAction, hvRight, hvRight, hβAction]

variable {R : Type u} [Field R] {M : Type v} [AddCommGroup M] [Module R M]
variable {G : Type w} [Group G]

private theorem isUnit_add_of_unit_nonunit {R₀ : Type*} [CommRing R₀] [IsLocalRing R₀]
    {a b : R₀} (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b) := by
  by_contra hab
  have hnb : ¬ IsUnit (-b) := fun h => hb (by simpa only [neg_neg] using h.neg)
  have hbad := IsLocalRing.nonunits_add hab hnb
  change ¬ IsUnit ((a + b) + -b) at hbad
  have hna : ¬ IsUnit a := by simpa only [add_neg_cancel_right] using hbad
  exact hna ha

/-- Over a local ring, two unimodular vectors in the same module are joined by
an actual linear equivalence. One common functional gives a dilatransvection. -/
theorem exists_equiv_joining_primitive_of_isLocalRing
    {R₀ : Type*} [CommRing R₀] [IsLocalRing R₀]
    {V₀ : Type*} [AddCommGroup V₀] [Module R₀ V₀]
    (x y : V₀) (hx : ∃ f : Module.Dual R₀ V₀, f x = 1)
    (hy : ∃ f : Module.Dual R₀ V₀, f y = 1) :
    ∃ T : V₀ ≃ₗ[R₀] V₀, T x = y := by
  classical
  obtain ⟨fx, hfx⟩ := hx
  obtain ⟨fy, hfy⟩ := hy
  obtain ⟨f, hxU, hyU⟩ :
      ∃ f : Module.Dual R₀ V₀, IsUnit (f x) ∧ IsUnit (f y) := by
    by_cases hxy : IsUnit (fx y)
    · exact ⟨fx, by rw [hfx]; exact isUnit_one, hxy⟩
    by_cases hyx : IsUnit (fy x)
    · exact ⟨fy, hyx, by rw [hfy]; exact isUnit_one⟩
    refine ⟨fx + fy, ?_, ?_⟩
    · change IsUnit (fx x + fy x)
      exact isUnit_add_of_unit_nonunit (by rw [hfx]; exact isUnit_one) hyx
    · change IsUnit (fx y + fy y)
      rw [add_comm]
      exact isUnit_add_of_unit_nonunit (by rw [hfy]; exact isUnit_one) hxy
  let l : Module.Dual R₀ V₀ := (↑hxU.unit⁻¹ : R₀) • f
  have hlx : l x = 1 := by
    change (↑hxU.unit⁻¹ : R₀) * f x = 1
    exact (congrArg ((↑hxU.unit⁻¹ : R₀) * ·) hxU.unit_spec.symm).trans
      (Units.inv_mul hxU.unit)
  have hly : IsUnit (l y) := hxU.unit⁻¹.isUnit.mul hyU
  have hUnit : IsUnit (1 + l (y - x)) := by
    have he : 1 + l (y - x) = l y := by rw [map_sub, hlx]; ring
    rw [he]
    exact hly
  refine ⟨LinearEquiv.dilatransvection hUnit, ?_⟩
  rw [LinearEquiv.dilatransvection.apply, hlx, one_smul]
  abel

private theorem exists_equiv_modifying_projection {R₀ : Type*} [CommRing R₀]
    {M₀ : Type*} [AddCommGroup M₀] [Module R₀ M₀] (P : M₀ →ₗ[R₀] M₀) (hP : ∀ x, P (P x) = P x)
    (T : M₀ ≃ₗ[R₀] M₀) (hT : ∀ x, T (P x) = P (T x)) :
    ∃ L : M₀ ≃ₗ[R₀] M₀, ∀ x, L x = x + (T (P x) - P x) := by
  have hInv (x : M₀) : T.symm (P x) = P (T.symm x) := by
    apply T.injective
    rw [T.apply_symm_apply, hT, T.apply_symm_apply]
  let F := T.toLinearMap.comp P + (LinearMap.id - P)
  let H := T.symm.toLinearMap.comp P + (LinearMap.id - P)
  have hF (x : M₀) : F x = T (P x) + (x - P x) := rfl
  have hH (x : M₀) : H x = T.symm (P x) + (x - P x) := rfl
  have hPF (x : M₀) : P (F x) = T (P x) := by
    rw [hF, map_add, map_sub, ← hT, hP, sub_self, add_zero]
  have hPH (x : M₀) : P (H x) = T.symm (P x) := by
    rw [hH, map_add, map_sub, ← hInv, hP, sub_self, add_zero]
  have hFH : F.comp H = LinearMap.id := by
    ext x
    change F (H x) = x
    rw [hF, hPH, T.apply_symm_apply, hH]
    abel
  have hHF : H.comp F = LinearMap.id := by
    ext x
    change H (F x) = x
    rw [hH, hPF, T.symm_apply_apply, hF]
    abel
  refine ⟨LinearEquiv.ofLinearMap F H hFH hHF, fun x => ?_⟩
  change F x = _
  rw [hF]
  abel

private theorem exists_isometry_modifying_projection {R₀ : Type*} [CommRing R₀]
    {M₀ : Type*} [AddCommGroup M₀] [Module R₀ M₀]
    (ρ : G →* M₀ ≃ₗ[R₀] M₀) (η : G →* R₀ˣ) (B : M₀ ≃ₗ[R₀] Module.Dual R₀ M₀)
    (hAlt : B.toLinearMap.IsAlt) (hB : ∀ g x y, B (ρ g x) (ρ g y) = (η g : R₀) * B x y)
    (P : M₀ →ₗ[R₀] M₀) (hP : ∀ x, P (P x) = P x) (hPρ : ∀ g x, P (ρ g x) = ρ g (P x))
    (n : G) (hη : IsUnit ((η n : R₀) - 1)) (hnFix : ∀ x, ρ n (P x) = P x)
    (T : M₀ ≃ₗ[R₀] M₀) (hT : ∀ g x, T (ρ g x) = ρ g (T x))
    (hTP : ∀ x, T (P x) = P (T x)) (x y : M₀) (hx : P x = x) (hxy : T x = y) :
    ∃ V : M₀ ≃ₗ[R₀] M₀, (∀ g z, V (ρ g z) = ρ g (V z)) ∧
      (∀ v w, B (V v) (V w) = B v w) ∧ V x = y := by
  obtain ⟨L, hL⟩ := exists_equiv_modifying_projection P hP T hTP
  let A := (B.trans L.dualMap).trans B.symm
  let d := (T.toLinearMap - LinearMap.id).comp P
  let d' := A.toLinearMap - LinearMap.id
  have hLd (v : M₀) : L v = v + d v := hL v
  have hAd (v : M₀) : A v = v + d' v := by
    change A v = v + (A v - v)
    abel
  have hAdj (v w : M₀) : B (A v) w = B v (L w) := by
    change B (B.symm (L.dualMap (B v))) w = _
    rw [B.apply_symm_apply, LinearEquiv.dualMap_apply]
  have hAdj' (v w : M₀) : B (d' v) w = B v (d w) := by
    change B (A v - v) w = _
    rw [map_sub]
    change B (A v) w - B v w = _
    rw [hAdj, hLd, map_add, add_sub_cancel_left]
  have hRightAdj (v w : M₀) : B (L v) w = B v (A w) := by
    have h₁ : -(B w (L v)) = B (L v) w := LinearMap.IsAlt.neg hAlt w (L v)
    have h₂ : -(B (A w) v) = B v (A w) := LinearMap.IsAlt.neg hAlt (A w) v
    rw [← h₁, ← h₂, hAdj]
  have hFixD (v : M₀) : ρ n (d v) = d v := by
    change ρ n (T (P v) - P v) = T (P v) - P v
    rw [map_sub, ← hT, hnFix]
  have hDN (v : M₀) : d (ρ n v) = d v := by
    change T (P (ρ n v)) - P (ρ n v) = T (P v) - P v
    rw [hPρ, hnFix]
  have hIso {v w : M₀} (hv : ρ n v = v) (hw : ρ n w = w) : B v w = 0 := by
    have h := hB n v w
    rw [hv, hw] at h
    have hzero : ((η n : R₀) - 1) * B v w = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact hη.mul_right_eq_zero.mp hzero
  have hd'Zero {v : M₀} (hv : ρ n v = v) : d' v = 0 := by
    apply B.injective
    ext w
    rw [hAdj', map_zero]
    exact hIso hv (hFixD w)
  have hdEig (v : M₀) : ρ n (d' v) = (η n : R₀) • d' v := by
    apply B.injective
    ext w
    obtain ⟨z, rfl⟩ := (ρ n).surjective w
    rw [hB, map_smul]
    change (η n : R₀) * B (d' v) z = (η n : R₀) * B (d' v) (ρ n z)
    rw [hAdj', hAdj', hDN]
  have hdZero (v : M₀) : d (d' v) = 0 := by
    have h : (η n : R₀) • d (d' v) = d (d' v) := by rw [← map_smul, ← hdEig, hDN]
    have hzero : ((η n : R₀) - 1) • d (d' v) = 0 := by rw [sub_smul, one_smul, h, sub_self]
    exact hη.smul_eq_zero.mp hzero
  have hComm (v : M₀) : A (L v) = L (A v) := by
    calc
      _ = A v + A (d v) := by rw [hLd v, map_add]
      _ = A v + d v := by rw [hAd (d v), hd'Zero (hFixD v), add_zero]
      _ = A v + d (A v) := by rw [hAd v, map_add, hdZero, add_zero]
      _ = _ := (hLd (A v)).symm
  have hLρ (g : G) (v : M₀) : L (ρ g v) = ρ g (L v) := by
    rw [hL, hL, hPρ, hT, map_add, map_sub]
  have hAρ (g : G) (v : M₀) : A (ρ g v) = ρ g (A v) := by
    apply B.injective
    ext w
    obtain ⟨z, rfl⟩ := (ρ g).surjective w
    rw [hAdj, hLρ, hB, hB, hAdj]
  have hAinvρ (g : G) (v : M₀) : A.symm (ρ g v) = ρ g (A.symm v) := by
    apply A.injective
    rw [A.apply_symm_apply, hAρ, A.apply_symm_apply]
  let V := A.symm.trans L
  refine ⟨V, ?_, ?_, ?_⟩
  · intro g v
    change L (A.symm (ρ g v)) = ρ g (L (A.symm v))
    rw [hAinvρ, hLρ]
  · intro v w
    change B (L (A.symm v)) (L (A.symm w)) = B v w
    rw [← hAdj, hComm, A.apply_symm_apply, hRightAdj, A.apply_symm_apply]
  · have hxn : ρ n x = x := hx ▸ hnFix x
    have hxA : A x = x := by rw [hAd, hd'Zero hxn, add_zero]
    have hxInv : A.symm x = x := A.symm_apply_eq.mpr hxA.symm
    change L (A.symm x) = y
    rw [hxInv, hL, hx, hxy]
    abel

private theorem exists_normal_inertia_projection {R₀ : Type*} [CommRing R₀]
    {M₀ : Type*} [AddCommGroup M₀] [Module R₀ M₀] (ρ : G →* M₀ ≃ₗ[R₀] M₀) (N : Subgroup G)
    [N.Normal] [Fintype N] (hN : IsUnit (Fintype.card N : R₀)) :
    ∃ P : M₀ →ₗ[R₀] M₀,
      (∀ n : N, ∀ x, ρ n.val (P x) = P x) ∧
      (∀ g x, P (ρ g x) = ρ g (P x)) ∧
      (∀ x, (∀ n : N, ρ n.val x = x) → P x = x) ∧
      ∀ x, P x = (↑hN.unit⁻¹ : R₀) • ∑ n : N, ρ n.val x := by
  let c := (↑hN.unit⁻¹ : R₀)
  let P : M₀ →ₗ[R₀] M₀ := c • ∑ n : N, (ρ n.val).toLinearMap
  have hP (x : M₀) : P x = c • ∑ n : N, ρ n.val x := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_toLinearMap]
  have hρ (g h : G) (x : M₀) : ρ (g * h) x = ρ g (ρ h x) := by
    rw [map_mul]
    rfl
  refine ⟨P, ?_, ?_, ?_, hP⟩
  · intro n x
    rw [hP, map_smul, map_sum]
    apply congrArg (c • ·)
    apply Fintype.sum_equiv (Equiv.mulLeft n)
    intro k
    exact (hρ n.val k.val x).symm
  · intro g x
    rw [hP, hP, map_smul, map_sum]
    apply congrArg (c • ·)
    apply Fintype.sum_equiv (MulAut.conjNormal g : MulAut N).symm.toEquiv
    intro n
    rw [← hρ, ← hρ]
    apply congrArg (fun t : G => ρ t x)
    change n.val * g = g * ↑((MulAut.conjNormal g : MulAut N).symm n)
    rw [MulAut.conjNormal_symm_apply]
    rw [← mul_assoc, mul_inv_cancel_left]
  · intro x hx
    rw [hP]
    simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R₀, smul_smul]
    rw [← hN.unit_spec, Units.inv_mul, one_smul]

private theorem exists_equivariant_equiv_joining_primitive_of_regular_coordinates
    {R₀ : Type*} [CommRing R₀] [IsLocalRing R₀]
    {M₀ : Type*} [AddCommGroup M₀] [Module R₀ M₀]
    {V₀ : Type z} [AddCommGroup V₀] [Module R₀ V₀] (ρ : G →* M₀ ≃ₗ[R₀] M₀)
    (e : (G → V₀) ≃ₗ[R₀] M₀) (he : ∀ g (f : G → V₀), e (fun t => f (g⁻¹ * t)) = ρ g (e f))
    (x y : M₀) (hx : ∃ f : Module.Dual R₀ M₀, f x = 1)
    (hy : ∃ f : Module.Dual R₀ M₀, f y = 1) (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ T : M₀ ≃ₗ[R₀] M₀, (∀ g v, T (ρ g v) = ρ g (T v)) ∧ T x = y := by
  have hShift (g : G) (v : M₀) : e.symm (ρ g v) = fun t => e.symm v (g⁻¹ * t) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hConst (v : M₀) (hv : ∀ g, ρ g v = v) (t : G) : e.symm v t = e.symm v 1 := by
    have h := congrFun (hShift t v) t
    change e.symm (ρ t v) t = e.symm v (t⁻¹ * t) at h
    rw [hv, inv_mul_cancel] at h
    exact h
  have hPrimitive (v : M₀) (hv : ∀ g, ρ g v = v)
      (hvp : ∃ f : Module.Dual R₀ M₀, f v = 1) :
      ∃ f : Module.Dual R₀ V₀, f (e.symm v 1) = 1 := by
    obtain ⟨φ, hφ⟩ := hvp
    let c : V₀ →ₗ[R₀] (G → V₀) := LinearMap.pi (fun _ => LinearMap.id)
    refine ⟨φ.comp (e.toLinearMap.comp c), ?_⟩
    change φ (e (fun _ => e.symm v 1)) = 1
    have hv' : e (fun _ => e.symm v 1) = v := by
      calc
        e (fun _ => e.symm v 1) = e (e.symm v) :=
          congrArg e (funext fun t => (hConst v hv t).symm)
        _ = v := e.apply_symm_apply v
    rw [hv', hφ]
  obtain ⟨C, hC⟩ := exists_equiv_joining_primitive_of_isLocalRing
    (e.symm x 1) (e.symm y 1) (hPrimitive x hX hx) (hPrimitive y hY hy)
  let T := (e.symm.trans (LinearEquiv.piCongrRight fun _ : G => C)).trans e
  refine ⟨T, ?_, ?_⟩
  · intro g v
    change e (fun t => C (e.symm (ρ g v) t)) = ρ g (e (fun t => C (e.symm v t)))
    rw [hShift, ← he]
  · apply e.symm.injective
    change e.symm (e (fun t => C (e.symm x t))) = e.symm y
    rw [e.symm_apply_apply]
    funext t
    rw [hConst x hX t, hC, hConst y hY t]

/-- Two primitive invariant vectors in a regular module over a local ring are joined
by an equivariant isometry when the inertia character has a unit difference from one.
The regular module is given in function coordinates, with left translation on the argument. -/
theorem exists_equivariant_isometry_joining_primitive_of_nontrivial_inertia
    {R₀ : Type*} [CommRing R₀] [IsLocalRing R₀]
    {M₀ : Type*} [AddCommGroup M₀] [Module R₀ M₀]
    {V₀ : Type z} [AddCommGroup V₀] [Module R₀ V₀] (ρ : G →* M₀ ≃ₗ[R₀] M₀)
    (e : (G → V₀) ≃ₗ[R₀] M₀) (he : ∀ g (f : G → V₀), e (fun t => f (g⁻¹ * t)) = ρ g (e f))
    (N : Subgroup G) [N.Normal] [Fintype N] (hN : IsUnit (Fintype.card N : R₀))
    (η : G →* R₀ˣ) (hn : ∃ n : N, IsUnit ((η n.val : R₀) - 1))
    (B : M₀ ≃ₗ[R₀] Module.Dual R₀ M₀) (hAlt : B.toLinearMap.IsAlt)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = (η g : R₀) * B x y)
    (x y : M₀) (hx : ∃ f : Module.Dual R₀ M₀, f x = 1)
    (hy : ∃ f : Module.Dual R₀ M₀, f y = 1) (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : M₀ ≃ₗ[R₀] M₀, (∀ g z, U (ρ g z) = ρ g (U z)) ∧
      (∀ z w, B (U z) (U w) = B z w) ∧ U x = y := by
  obtain ⟨T, hT, hxy⟩ := exists_equivariant_equiv_joining_primitive_of_regular_coordinates ρ e he
    x y hx hy hX hY
  obtain ⟨n, hη⟩ := hn
  obtain ⟨P, hPFix, hPρ, hPOn, hFormula⟩ := exists_normal_inertia_projection ρ N hN
  have hTP (v : M₀) : T (P v) = P (T v) := by
    rw [hFormula v, hFormula (T v), map_smul, map_sum]
    simp only [hT]
  exact exists_isometry_modifying_projection ρ η B hAlt hB P
    (fun v => hPOn _ (fun k => hPFix k v)) hPρ n.val hη (hPFix n) T hT hTP x y
    (hPOn x fun k => hX k.val) hxy

/-- In a regular module over a field, any two nonzero invariant vectors are related by
an equivariant isometry when the pairing twist is nontrivial on finite normal inertia.
The regular module is given in function coordinates, with left translation on the argument. -/
theorem exists_equivariant_isometry_joining_invariant_of_nontrivial_inertia
    {V : Type z} [AddCommGroup V] [Module R V] (ρ : G →* M ≃ₗ[R] M)
    (e : (G → V) ≃ₗ[R] M) (he : ∀ g (f : G → V), e (fun t => f (g⁻¹ * t)) = ρ g (e f))
    (N : Subgroup G) [N.Normal] [Fintype N] (hN : (Fintype.card N : R) ≠ 0)
    (η : G →* Rˣ) (hn : ∃ n : N, (η n.val : R) ≠ 1)
    (B : M ≃ₗ[R] Module.Dual R M) (hAlt : B.toLinearMap.IsAlt)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = (η g : R) * B x y)
    (x y : M) (hx : x ≠ 0) (hy : y ≠ 0) (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : M ≃ₗ[R] M, (∀ g z, U (ρ g z) = ρ g (U z)) ∧
      (∀ z w, B (U z) (U w) = B z w) ∧ U x = y := by
  exact exists_equivariant_isometry_joining_primitive_of_nontrivial_inertia ρ e he N
    (isUnit_iff_ne_zero.mpr hN) η
    (by obtain ⟨n, hn⟩ := hn; exact ⟨n, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)⟩)
    B hAlt hB x y (Module.Projective.exists_dual_eq_one R hx)
    (Module.Projective.exists_dual_eq_one R hy) hX hY

section Integral

variable {R₀ : Type*} {V₀ : Type*} [CommRing R₀] [AddCommGroup V₀] [Module R₀ V₀]

private theorem exists_alternating_isometry_of_unit_pairing
    (B : V₀ →ₗ[R₀] V₀ →ₗ[R₀] R₀) (hAlt : B.IsAlt) (x y : V₀)
    (hxy : IsUnit (B x y)) :
    ∃ T : V₀ ≃ₗ[R₀] V₀, (∀ v w, B (T v) (T w) = B v w) ∧ T x = y := by
  let a : R₀ := ↑hxy.unit⁻¹
  let z := y - x
  let f : Module.Dual R₀ V₀ := a • B.flip z
  have hf (v : V₀) : f v = a * B v z := rfl
  have hfz : f z = 0 := by rw [hf, hAlt z, mul_zero]
  let T : V₀ ≃ₗ[R₀] V₀ := LinearEquiv.transvection hfz
  refine ⟨T, fun v w => ?_, ?_⟩
  · change B (v + f v • z) (w + f w • z) = B v w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hf, hAlt z]
    rw [← hAlt.neg w z]
    ring
  · have hfx : f x = 1 := by
      rw [hf]
      change a * B x (y - x) = 1
      rw [map_sub, hAlt x, sub_zero, ← hxy.unit_spec]
      exact Units.inv_mul hxy.unit
    change x + f x • (y - x) = y
    rw [hfx, one_smul]
    abel

/-- Primitive vectors in a perfect alternating module over a local ring are
joined by two of the existing symplectic transvections. Primitivity is witnessed
by a functional taking the value one; no reduction to a field is assumed. -/
theorem exists_isometry_joining_primitive_of_isLocalRing [IsLocalRing R₀]
    (B : V₀ ≃ₗ[R₀] Module.Dual R₀ V₀) (hAlt : B.toLinearMap.IsAlt)
    (x y : V₀) (hx : ∃ f : Module.Dual R₀ V₀, f x = 1)
    (hy : ∃ f : Module.Dual R₀ V₀, f y = 1) :
    ∃ T : V₀ ≃ₗ[R₀] V₀, (∀ v w, B (T v) (T w) = B v w) ∧ T x = y := by
  classical
  obtain ⟨fx, hfx⟩ := hx
  obtain ⟨fy, hfy⟩ := hy
  let u := B.symm (-fx)
  let v := B.symm (-fy)
  have hxu : B x u = 1 := by
    have hu : B u x = -1 := by
      change B (B.symm (-fx)) x = -1
      rw [B.apply_symm_apply, LinearMap.neg_apply, hfx]
    have h := hAlt.neg u x
    change -B u x = B x u at h
    rw [hu, neg_neg] at h
    exact h.symm
  have hyv : B y v = 1 := by
    have hv : B v y = -1 := by
      change B (B.symm (-fy)) y = -1
      rw [B.apply_symm_apply, LinearMap.neg_apply, hfy]
    have h := hAlt.neg v y
    change -B v y = B y v at h
    rw [hv, neg_neg] at h
    exact h.symm
  obtain ⟨z, hxz, hyz⟩ : ∃ z : V₀, IsUnit (B x z) ∧ IsUnit (B y z) := by
    by_cases hyu : IsUnit (B y u)
    · exact ⟨u, by rw [hxu]; exact isUnit_one, hyu⟩
    by_cases hxv : IsUnit (B x v)
    · exact ⟨v, hxv, by rw [hyv]; exact isUnit_one⟩
    refine ⟨u + v, ?_, ?_⟩
    · rw [map_add]
      exact isUnit_add_of_unit_nonunit (by rw [hxu]; exact isUnit_one) hxv
    · rw [map_add, add_comm]
      exact isUnit_add_of_unit_nonunit (by rw [hyv]; exact isUnit_one) hyu
  have hzy : IsUnit (B z y) := by
    have h := hAlt.neg y z
    change -B y z = B z y at h
    rw [← h]
    exact hyz.neg
  obtain ⟨T, hT, hTx⟩ :=
    exists_alternating_isometry_of_unit_pairing B.toLinearMap hAlt x z hxz
  obtain ⟨U, hU, hUz⟩ :=
    exists_alternating_isometry_of_unit_pairing B.toLinearMap hAlt z y hzy
  refine ⟨T.trans U, fun v w => (hU (T v) (T w)).trans (hT v w), ?_⟩
  exact (congrArg U hTx).trans hUz

/-- The same local-ring isometry acts on every regular coordinate. It commutes
with translation and preserves every weighted sum of the original alternating
form, including weights with a nontrivial principal-unit character. -/
theorem exists_weightedRegular_isometry_joining_constants [IsLocalRing R₀]
    {G₀ : Type*} [Group G₀] [Fintype G₀]
    (B : V₀ ≃ₗ[R₀] Module.Dual R₀ V₀) (hAlt : B.toLinearMap.IsAlt)
    (weight : G₀ → R₀) (x y : V₀)
    (hx : ∃ f : Module.Dual R₀ V₀, f x = 1)
    (hy : ∃ f : Module.Dual R₀ V₀, f y = 1) :
    ∃ T : (G₀ → V₀) ≃ₗ[R₀] (G₀ → V₀),
      (∀ (g : G₀) (f : G₀ → V₀), T (fun t => f (g⁻¹ * t)) = fun t => T f (g⁻¹ * t)) ∧
      (∀ f g, ∑ t : G₀, weight t * B (T f t) (T g t) =
        ∑ t : G₀, weight t * B (f t) (g t)) ∧ T (fun _ => x) = fun _ => y := by
  obtain ⟨E, hE, hxy⟩ := exists_isometry_joining_primitive_of_isLocalRing B hAlt x y hx hy
  let T : (G₀ → V₀) ≃ₗ[R₀] (G₀ → V₀) := LinearEquiv.piCongrRight (fun _ => E)
  refine ⟨T, fun _ _ => rfl, ?_, ?_⟩
  · intro f g
    apply Finset.sum_congr rfl
    intro t _
    change weight t * B (E (f t)) (E (g t)) = weight t * B (f t) (g t)
    rw [hE]
  · funext t
    exact hxy

end Integral


private theorem isNilpotent_augmentationIdeal_of_card_prime_pow
    (p a : ℕ) [Fact p.Prime] {C : Type*} [CommGroup C] [Finite C]
    (hCard : Nat.card C = p ^ a) :
    IsNilpotent (CompletedGroupAlgebra.groupAlgebraAugmentationIdeal (ZMod p) C) := by
  classical
  let A := MonoidAlgebra (ZMod p) C
  let : CharP A p := charP_of_injective_algebraMap
    (R := ZMod p) (A := A) (by
      intro r s h
      have h' := congrArg (CompletedGroupAlgebra.groupAlgebraAugmentation (ZMod p) C) h
      exact (CompletedGroupAlgebra.groupAlgebraAugmentation_algebraMap (ZMod p) C r).symm.trans
        (h'.trans (CompletedGroupAlgebra.groupAlgebraAugmentation_algebraMap (ZMod p) C s))) p
  let : Finite A := Finite.of_equiv (C → ZMod p)
    ((MonoidAlgebra.coeffEquiv : A ≃ (C →₀ ZMod p)).trans Finsupp.equivFunOnFinite).symm
  have hF : iterateFrobenius A p a =
      MonoidAlgebra.singleOneRingHom.comp
        ((iterateFrobenius (ZMod p) p a).comp
          (CompletedGroupAlgebra.groupAlgebraAugmentation (ZMod p) C)) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      change (MonoidAlgebra.single (1 : C) r) ^ (p ^ a) =
        MonoidAlgebra.single (1 : C)
          (CompletedGroupAlgebra.groupAlgebraAugmentation (ZMod p) C
            (MonoidAlgebra.single (1 : C) r) ^ (p ^ a))
      rw [CompletedGroupAlgebra.groupAlgebraAugmentation_single,
        MonoidAlgebra.single_pow, one_pow]
    · intro g
      change (MonoidAlgebra.single g (1 : ZMod p)) ^ (p ^ a) =
        MonoidAlgebra.single (1 : C)
          (CompletedGroupAlgebra.groupAlgebraAugmentation (ZMod p) C
            (MonoidAlgebra.single g (1 : ZMod p)) ^ (p ^ a))
      rw [CompletedGroupAlgebra.groupAlgebraAugmentation_single,
        MonoidAlgebra.single_pow, one_pow, ← hCard, pow_card_eq_one']
  apply (Ideal.FG.isNilpotent_iff_le_nilradical
    (IsNoetherian.noetherian
      (CompletedGroupAlgebra.groupAlgebraAugmentationIdeal (ZMod p) C))).mpr
  intro x hx
  apply mem_nilradical.mpr
  refine ⟨p ^ a, ?_⟩
  have hxAug := CompletedGroupAlgebra.mem_groupAlgebraAugmentationIdeal_iff.mp hx
  have h := DFunLike.congr_fun hF x
  change x ^ (p ^ a) = MonoidAlgebra.single (1 : C)
    (CompletedGroupAlgebra.groupAlgebraAugmentation (ZMod p) C x ^ (p ^ a)) at h
  rw [hxAug, zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero),
    MonoidAlgebra.single_zero] at h
  exact h


private theorem exists_perfect_constantCoefficientForm
    {k C ι : Type*} [Field k] [Finite k] [Group C] [Fintype C] [Finite ι]
    (B : (C → ι → k) ≃ₗ[k] Module.Dual k (C → ι → k))
    (hAlt : B.toLinearMap.IsAlt)
    (hAction : ∀ (g : C) (x y : C → ι → k),
      B (fun t => x (g⁻¹ * t)) (fun t => y (g⁻¹ * t)) = B x y)
    (hTwo : IsUnit (2 : k)) :
    ∃ b : (ι → k) ≃ₗ[k] Module.Dual k (ι → k), b.toLinearMap.IsAlt ∧
      ∀ (v : ι → k) (z : C → ι → k), B (fun _ => v) z = ∑ g : C, b v (z g) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let constantFamily : (ι → k) →ₗ[k] (C → ι → k) := LinearMap.pi fun _ => LinearMap.id
  let δ : (ι → k) →ₗ[k] (C → ι → k) := LinearMap.single k (fun _ : C => ι → k) 1
  let b : (ι → k) →ₗ[k] Module.Dual k (ι → k) :=
    δ.dualMap.comp (B.toLinearMap.comp constantFamily)
  have hb (v w : ι → k) : b v w = B (fun _ => v) (Pi.single (1 : C) w) := rfl
  have hShift (g h : C) (v : ι → k) :
      (fun t => Pi.single (M := fun _ : C => ι → k) h v (g⁻¹ * t)) =
        Pi.single (M := fun _ : C => ι → k) (g * h) v := by
    simpa only [Function.comp_def, Equiv.coe_mulLeft, Equiv.mulLeft_symm_apply, inv_inv] using
      Pi.single_comp_equiv (Equiv.mulLeft g⁻¹) h v
  have hTranslate (g : C) (v w : ι → k) :
      B (fun _ => v) (Pi.single g w) = b v w := by
    have h := hAction g (fun _ => v) (Pi.single (1 : C) w)
    change B (fun _ => v)
      (fun t => Pi.single (M := fun _ : C => ι → k) (1 : C) w (g⁻¹ * t)) =
      B (fun _ => v) (Pi.single (M := fun _ : C => ι → k) (1 : C) w) at h
    rw [hShift, mul_one] at h
    exact h.trans (hb v w).symm
  have hFormula (v : ι → k) (z : C → ι → k) :
      B (fun _ => v) z = ∑ g : C, b v (z g) := by
    calc
      B (fun _ => v) z = B (fun _ => v) (∑ g : C, Pi.single g (z g)) :=
        congrArg (B (fun _ => v)) (Finset.univ_sum_single z).symm
      _ = ∑ g : C, B (fun _ => v) (Pi.single g (z g)) := map_sum _ _ _
      _ = ∑ g : C, b v (z g) := Finset.sum_congr rfl fun g _ => hTranslate g v (z g)
  have hSum (v w : ι → k) :
      ∑ g : C, B (Pi.single g v) (Pi.single (1 : C) w) = b v w := by
    rw [← LinearMap.sum_apply, ← map_sum B, Finset.univ_sum_single]
    exact (hb v w).symm
  have hSwap (g : C) (v w : ι → k) :
      B (Pi.single g v) (Pi.single (1 : C) w) =
        -B (Pi.single g⁻¹ w) (Pi.single (1 : C) v) := by
    have h := hAction g (Pi.single g⁻¹ w) (Pi.single (1 : C) v)
    rw [hShift, hShift, mul_inv_cancel, mul_one] at h
    exact (hAlt.neg (Pi.single (1 : C) w) (Pi.single g v)).symm.trans (congrArg Neg.neg h)
  have hSkew (v w : ι → k) : b v w = -b w v := by
    have hInv : (∑ g : C, B (Pi.single g⁻¹ w) (Pi.single (1 : C) v)) =
        ∑ g : C, B (Pi.single g w) (Pi.single (1 : C) v) := by
      apply Fintype.sum_equiv (Equiv.inv C)
      intro g
      rfl
    calc
      b v w = ∑ g : C, B (Pi.single g v) (Pi.single (1 : C) w) := (hSum v w).symm
      _ = ∑ g : C, -B (Pi.single g⁻¹ w) (Pi.single (1 : C) v) :=
        Finset.sum_congr rfl fun g _ => hSwap g v w
      _ = -(∑ g : C, B (Pi.single g⁻¹ w) (Pi.single (1 : C) v)) :=
        Finset.sum_neg_distrib fun g : C => B (Pi.single g⁻¹ w) (Pi.single (1 : C) v)
      _ = -b w v := congrArg Neg.neg (hInv.trans (hSum w v))
  have hAltB : b.IsAlt := by
    intro v
    have hZero : (2 : k) * b v v = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp (hSkew v v)
    exact hTwo.mul_left_cancel (hZero.trans (mul_zero _).symm)
  have hInj : Function.Injective b := by
    intro v w h
    have hB : B (fun _ => v) = B (fun _ => w) := by
      apply LinearMap.ext
      intro z
      rw [hFormula, hFormula]
      exact Finset.sum_congr rfl fun g _ => DFunLike.congr_fun h (z g)
    exact congrFun (B.injective hB) 1
  let e : (ι → k) ≃ₗ[k] Module.Dual k (ι → k) := (Pi.basisFun k ι).toDualEquiv
  have hSelf : Function.Surjective (e.symm ∘ b) :=
    Finite.surjective_of_injective (e.symm.injective.comp hInj)
  have hSurj : Function.Surjective b := by
    intro f
    obtain ⟨v, hv⟩ := hSelf (e.symm f)
    exact ⟨v, e.symm.injective hv⟩
  exact ⟨LinearEquiv.ofBijective b ⟨hInj, hSurj⟩, hAltB, hFormula⟩

/-- Every invariant direction at a nonzero invariant vector is obtained from
an equivariant skew endomorphism for the original perfect alternating form.
The scalar character is trivial on the whole group. The coefficient form is
extracted from that same pairing and the supplied regular representation. -/
theorem exists_equivariant_skewEndomorphism_joining_invariant_of_trivial_twist
    [Finite R] [Finite G] {ι : Type*} [Finite ι]
    (ρ : Representation R G M) (reg : (Representation.free R G ι).Equiv ρ)
    (B : M ≃ₗ[R] Module.Dual R M) (hAlt : B.toLinearMap.IsAlt)
    (hAction : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hTwo : IsUnit (2 : R))
    (x y : M) (hx : x ≠ 0) (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ D : Module.End R M, (∀ g z, D (ρ g z) = ρ g (D z)) ∧
      (∀ z t, B (D z) t + B z (D t) = 0) ∧ D x = y := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨e, he⟩ := regularFunctionCoordinates ρ reg
  let B' : (G → ι → R) ≃ₗ[R] Module.Dual R (G → ι → R) :=
    e.trans (B.trans e.dualMap)
  have hAlt' : B'.toLinearMap.IsAlt := fun z => hAlt (e z)
  have hAction' (g : G) (z t : G → ι → R) :
      B' (fun a => z (g⁻¹ * a)) (fun a => t (g⁻¹ * a)) = B' z t := by
    change B (e (fun a => z (g⁻¹ * a))) (e (fun a => t (g⁻¹ * a))) = B (e z) (e t)
    rw [he, he]
    exact hAction g (e z) (e t)
  obtain ⟨b, hb, hFormula⟩ := exists_perfect_constantCoefficientForm B' hAlt' hAction' hTwo
  have hShift (g : G) (z : M) :
      e.symm (ρ g z) = fun t => e.symm z (g⁻¹ * t) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hConst (z : M) (hz : ∀ g, ρ g z = z) (t : G) :
      e.symm z t = e.symm z 1 := by
    have h := congrFun (hShift t z) t
    change e.symm (ρ t z) t = e.symm z (t⁻¹ * t) at h
    rw [hz, inv_mul_cancel] at h
    exact h
  have hCoordinates (z : M) (hz : ∀ g, ρ g z = z) :
      e (fun _ => e.symm z 1) = z :=
    e.toEquiv.eq_symm_apply.mp (funext fun t => (hConst z hz t).symm)
  let v : ι → R := e.symm x 1
  let w : ι → R := e.symm y 1
  have hv : v ≠ 0 := by
    intro hv
    apply hx
    rw [← hCoordinates x hX]
    change e (fun _ => v) = 0
    rw [hv]
    exact e.map_zero
  have hbv : b v ≠ 0 := by
    intro h
    apply hv
    apply b.injective
    rw [h, map_zero]
  obtain ⟨a, ha⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self R) hbv 1
  let T : Module.End R (ι → R) :=
    (b.toLinearMap.flip a).smulRight w + (b.toLinearMap.flip w).smulRight a -
      b v w • (b.toLinearMap.flip a).smulRight a
  have hT (z : ι → R) :
      T z = b z a • w + b z w • a - b v w • (b z a • a) := rfl
  have hTv : T v = w := by
    rw [hT, ha, one_smul, one_smul, add_sub_cancel_right]
  have hTSkew (z t : ι → R) : b (T z) t + b z (T t) = 0 := by
    rw [hT, hT]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    have htw : b w t = -b t w := (hb.neg t w).symm
    have hta : b a t = -b t a := (hb.neg t a).symm
    rw [htw, hta]
    ring
  let L : Module.End R (G → ι → R) :=
    LinearMap.pi fun g => T.comp (LinearMap.proj g)
  have hLAction (g : G) (z : G → ι → R) :
      L (fun a => z (g⁻¹ * a)) = fun a => L z (g⁻¹ * a) := rfl
  let A : Module.End R (G → ι → R) :=
    B'.symm.toLinearMap.comp (L.dualMap.comp B'.toLinearMap)
  have hAdj (z t : G → ι → R) : B' (A z) t = B' z (L t) := by
    change B' (B'.symm (L.dualMap (B' z))) t = B' z (L t)
    rw [B'.apply_symm_apply]
    rfl
  have hAdjRight (z t : G → ι → R) : B' (L z) t = B' z (A t) := by
    calc
      B' (L z) t = -B' t (L z) := (hAlt'.neg t (L z)).symm
      _ = -B' (A t) z := congrArg Neg.neg (hAdj t z).symm
      _ = B' z (A t) := hAlt'.neg (A t) z
  have hAAction (g : G) (z : G → ι → R) :
      A (fun a => z (g⁻¹ * a)) = fun a => A z (g⁻¹ * a) := by
    apply B'.injective
    apply LinearMap.ext
    intro u
    obtain ⟨t, rfl⟩ : ∃ t : G → ι → R, (fun a => t (g⁻¹ * a)) = u := by
      refine ⟨fun a => u (g * a), ?_⟩
      funext a
      change u (g * (g⁻¹ * a)) = u a
      rw [mul_inv_cancel_left]
    rw [hAdj, hLAction, hAction', hAction', hAdj]
  have hAConst (u : ι → R) : A (fun _ => u) = -(fun _ : G => T u) := by
    apply B'.injective
    apply LinearMap.ext
    intro z
    rw [hAdj, map_neg]
    change B' (fun _ => u) (L z) = -B' (fun _ => T u) z
    calc
      B' (fun _ => u) (L z) = ∑ g : G, b u (T (z g)) := hFormula u (L z)
      _ = ∑ g : G, -b (T u) (z g) := by
        apply Finset.sum_congr rfl
        intro g _
        exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans (hTSkew u (z g)))
      _ = -(∑ g : G, b (T u) (z g)) := Finset.sum_neg_distrib fun g => b (T u) (z g)
      _ = -B' (fun _ => T u) z := congrArg Neg.neg (hFormula (T u) z).symm
  let half : R := ↑hTwo.unit⁻¹
  have hHalf : half * 2 = 1 :=
    (congrArg (half * ·) hTwo.unit_spec.symm).trans (Units.inv_mul hTwo.unit)
  let D' : Module.End R (G → ι → R) := half • (L - A)
  have hDAction (g : G) (z : G → ι → R) :
      D' (fun a => z (g⁻¹ * a)) = fun a => D' z (g⁻¹ * a) := by
    change half • (L (fun a => z (g⁻¹ * a)) - A (fun a => z (g⁻¹ * a))) = _
    rw [hLAction, hAAction]
    rfl
  have hDSkew (z t : G → ι → R) : B' (D' z) t + B' z (D' t) = 0 := by
    change B' (half • (L z - A z)) t + B' z (half • (L t - A t)) = 0
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [hAdj, hAdjRight]
    ring
  have hDConst (u : ι → R) : D' (fun _ => u) = fun _ => T u := by
    change half • (L (fun _ => u) - A (fun _ => u)) = _
    rw [hAConst]
    funext g i
    change half * (T u i - -(T u i)) = T u i
    rw [sub_neg_eq_add, ← two_mul, ← mul_assoc, hHalf, one_mul]
  let D : Module.End R M := e.toLinearMap.comp (D'.comp e.symm.toLinearMap)
  have hD (z : G → ι → R) : D (e z) = e (D' z) := by
    change e (D' (e.symm (e z))) = e (D' z)
    rw [e.symm_apply_apply]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro g z
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [← he, hD, hDAction, he, hD]
  · intro z t
    obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨t, rfl⟩ := e.surjective t
    rw [hD, hD]
    exact hDSkew z t
  · rw [← hCoordinates x hX, hD, hDConst]
    change e (fun _ => T v) = y
    rw [hTv]
    exact hCoordinates y hY

private theorem exists_equivariant_isometry_of_cyclic_regular_agreement
    (p a : ℕ) [Fact p.Prime] {C M₀ ι : Type*} [CommGroup C] [Finite C]
    [AddCommGroup M₀] [Module (ZMod p) M₀] [Finite ι]
    (hCard : Nat.card C = p ^ a)
    (ρ : Representation (ZMod p) C M₀)
    (reg : (Representation.free (ZMod p) C ι).Equiv ρ)
    (B : M₀ ≃ₗ[ZMod p] Module.Dual (ZMod p) M₀)
    (F : LinearMap.BilinForm (ZMod p) M₀)
    (hBAlt : B.toLinearMap.IsAlt) (hFAlt : F.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hFAction : ∀ g x y, F (ρ g x) (ρ g y) = F x y)
    (hMatch : ∀ x, (∀ g, ρ g x = x) → F x = B x) (hTwo : IsUnit (2 : ZMod p)) :
    ∃ U : M₀ ≃ₗ[ZMod p] M₀, (∀ g x, U (ρ g x) = ρ g (U x)) ∧
      (∀ x y, F (U x) (U y) = B x y) ∧
      ∀ x, (∀ g, ρ g x = x) → U x = x := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype ι := Fintype.ofFinite ι
  let A := MonoidAlgebra (ZMod p) C
  let I : Ideal A := CompletedGroupAlgebra.groupAlgebraAugmentationIdeal (ZMod p) C
  let : Finite A := Finite.of_equiv (C → ZMod p)
    ((MonoidAlgebra.coeffEquiv : A ≃ (C →₀ ZMod p)).trans Finsupp.equivFunOnFinite).symm
  let ρ₀ := Representation.free (ZMod p) C ι
  let regMap : ρ₀.asModule →ₗ[A] ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule ρ₀ ρ reg.toIntertwiningMap
  have hRegMap (x : ρ₀.asModule) :
      ρ.asModuleEquiv (regMap x) = reg (ρ₀.asModuleEquiv x) := rfl
  have hRegBij : Function.Bijective regMap := by
    constructor
    · intro x y h
      apply ρ₀.asModuleEquiv.injective
      apply reg.injective
      exact (hRegMap x).symm.trans ((congrArg ρ.asModuleEquiv h).trans (hRegMap y))
    · intro y
      obtain ⟨x, hx⟩ := reg.surjective (ρ.asModuleEquiv y)
      refine ⟨ρ₀.asModuleEquiv.symm x, ?_⟩
      apply ρ.asModuleEquiv.injective
      rw [hRegMap, ρ₀.asModuleEquiv.apply_symm_apply]
      exact hx
  let regA : ρ₀.asModule ≃ₗ[A] ρ.asModule := LinearEquiv.ofBijective regMap hRegBij
  let basis : Module.Basis ι A ρ.asModule :=
    (Representation.freeAsModuleBasis (ZMod p) C ι).map regA
  let toMatrix : Module.End A ρ.asModule ≃ₐ[A] Matrix ι ι A :=
    LinearMap.toMatrixAlgEquiv basis
  let c : Module.End (ZMod p) M₀ := B.symm.toLinearMap.comp F
  have hCompare (x y : M₀) : B (c x) y = F x y := by
    change B (B.symm (F x)) y = F x y
    rw [B.apply_symm_apply]
  have hcFix (x : M₀) (hx : ∀ g, ρ g x = x) : c x = x := by
    change B.symm (F x) = x
    rw [hMatch x hx, B.symm_apply_apply]
  have hcAction (g : C) (x : M₀) : c (ρ g x) = ρ g (c x) := by
    apply B.injective
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := (Representation.apply_bijective ρ g).surjective y
    rw [hCompare, hFAction, hBAction, hCompare]
  let cI : ρ.IntertwiningMap ρ := ⟨c, fun g => LinearMap.ext fun x => hcAction g x⟩
  let cA : Module.End A ρ.asModule := Representation.IntertwiningMap.equivAlgEnd ρ cI
  have hcA (x : ρ.asModule) : ρ.asModuleEquiv (cA x) = c (ρ.asModuleEquiv x) := rfl
  let dA : Module.End A ρ.asModule := cA - 1
  let normElement : A := ∑ g : C, MonoidAlgebra.single g (1 : ZMod p)
  have hNormMap : ρ.asAlgebraHom normElement = ρ.norm := by
    change ρ.asAlgebraHom (∑ g : C, MonoidAlgebra.single g (1 : ZMod p)) = ∑ g : C, ρ g
    rw [map_sum]
    exact Finset.sum_congr rfl fun g _ => Representation.asAlgebraHom_single_one ρ g
  have hNorm (x : ρ.asModule) :
      ρ.asModuleEquiv (normElement • x) = ρ.norm (ρ.asModuleEquiv x) := by
    rw [Representation.asModuleEquiv_map_smul, hNormMap]
  have hKillsNorm (x : ρ.asModule) : dA (normElement • x) = 0 := by
    apply ρ.asModuleEquiv.injective
    change ρ.asModuleEquiv (cA (normElement • x) - normElement • x) = ρ.asModuleEquiv 0
    rw [map_sub, map_zero, hcA, hNorm, hcFix _
      (fun g => Representation.self_norm_apply ρ g (ρ.asModuleEquiv x)), sub_self]
  have hLeftNorm (x : A) :
      (Representation.leftRegular (ZMod p) C).norm x = normElement * x := by
    have h : (Representation.leftRegular (ZMod p) C).asAlgebraHom normElement =
        (Representation.leftRegular (ZMod p) C).norm := by
      change (Representation.leftRegular (ZMod p) C).asAlgebraHom
          (∑ g : C, MonoidAlgebra.single g (1 : ZMod p)) =
        ∑ g : C, Representation.leftRegular (ZMod p) C g
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ =>
        Representation.asAlgebraHom_single_one (Representation.leftRegular (ZMod p) C) g
    exact (congrArg (fun f => f x) h).symm.trans
      (Representation.asAlgebraHom_ofMulAction_smul_eq_mul normElement x)
  have hAug (x : ρ.asModule) (i : ι) : basis.repr (dA x) i ∈ I := by
    have hKill : normElement • dA x = 0 :=
      (dA.map_smul normElement x).symm.trans (hKillsNorm x)
    have hCoeff : normElement * basis.repr (dA x) i = 0 := by
      have h := congrArg (fun z => basis.repr z i) hKill
      simpa only [map_smul, map_zero, smul_apply, zero_apply, smul_eq_mul] using h
    have hZero := (Representation.leftRegular_norm_eq_zero_iff
      (basis.repr (dA x) i)).mp ((hLeftNorm _).trans hCoeff)
    apply CompletedGroupAlgebra.mem_groupAlgebraAugmentationIdeal_iff.mpr
    change MonoidAlgebra.lift (ZMod p) (ZMod p) C (1 : C →* ZMod p)
      (basis.repr (dA x) i) = 0
    simpa only [MonoidAlgebra.lift_apply, MonoidHom.one_apply,
      Finsupp.linearCombination_apply] using hZero
  have hMatrix : toMatrix cA - 1 ∈ I.matrix ι := by
    have h : toMatrix dA ∈ I.matrix ι := by
      change ∀ i j, LinearMap.toMatrixAlgEquiv basis dA i j ∈ I
      intro i j
      rw [LinearMap.toMatrixAlgEquiv_apply]
      exact hAug (basis j) i
    simpa only [dA, map_sub, map_one] using h
  have hPow (n : ℕ) : (I.matrix ι) ^ n ≤ (I ^ n).matrix ι := by
    induction n with
    | zero =>
      simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.matrix_top, le_refl]
    | succ n ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro X hX Y hY
      change ∀ i j, (X * Y) i j ∈ I ^ n * I
      intro i j
      rw [Matrix.mul_apply]
      apply (I ^ n * I).sum_mem
      intro t _
      exact Ideal.mul_mem_mul (ih hX i t) (hY t j)
  obtain ⟨n, hn⟩ := isNilpotent_augmentationIdeal_of_card_prime_pow p a hCard
  have hNil : (I.matrix ι) ^ n = ⊥ := by
    apply le_antisymm _ bot_le
    have h := hPow n
    change I ^ n = ⊥ at hn
    simpa only [hn, Ideal.matrix_bot] using h
  let : Finite (I.matrix ι) := Finite.of_injective Subtype.val Subtype.coe_injective
  have hTwoMatrix : IsUnit (2 : Matrix ι ι A) := by
    simpa only [map_ofNat] using hTwo.map (algebraMap (ZMod p) (Matrix ι ι A))
  obtain ⟨_, hUnit, _, _, hCorrect⟩ :=
    finite_power_correction (I.matrix ι) hTwoMatrix hNil hMatrix
  let k := (Nat.card (I.matrix ι) - 1) / 2
  have hUnitA : IsUnit (cA ^ k) := by
    have h := hUnit.map toMatrix.symm.toRingHom
    change IsUnit (toMatrix.symm ((toMatrix cA) ^ k)) at h
    rw [map_pow, toMatrix.symm_apply_apply] at h
    exact h
  have hCorrectA : cA ^ k * cA * cA ^ k = 1 := by
    have h := congrArg toMatrix.symm hCorrect
    simpa only [map_mul, map_pow, map_one, AlgEquiv.symm_apply_apply] using h
  let UA : ρ.asModule ≃ₗ[A] ρ.asModule :=
    LinearMap.GeneralLinearGroup.generalLinearEquiv A ρ.asModule hUnitA.unit
  let U : M₀ ≃ₗ[ZMod p] M₀ :=
    ρ.asModuleEquiv.symm.trans ((UA.restrictScalars (ZMod p)).trans ρ.asModuleEquiv)
  have hPowers (j : ℕ) (x : ρ.asModule) :
      ρ.asModuleEquiv ((cA ^ j) x) = (c ^ j) (ρ.asModuleEquiv x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change ρ.asModuleEquiv (cA ((cA ^ j) x)) = c ((c ^ j) (ρ.asModuleEquiv x))
      rw [hcA, ih]
  have hU (x : M₀) : U x = (c ^ k) x := by
    change ρ.asModuleEquiv ((hUnitA.unit : Module.End A ρ.asModule)
      (ρ.asModuleEquiv.symm x)) = (c ^ k) x
    rw [hUnitA.unit_spec, hPowers, ρ.asModuleEquiv.apply_symm_apply]
  have hCorrectEnd (x : M₀) : (c ^ k) (c ((c ^ k) x)) = x := by
    have h := congrArg (fun f : Module.End A ρ.asModule =>
      ρ.asModuleEquiv (f (ρ.asModuleEquiv.symm x))) hCorrectA
    change ρ.asModuleEquiv ((cA ^ k) (cA ((cA ^ k) (ρ.asModuleEquiv.symm x)))) =
      ρ.asModuleEquiv (ρ.asModuleEquiv.symm x) at h
    simpa only [hPowers, hcA, ρ.asModuleEquiv.apply_symm_apply] using h
  have hAdj (x y : M₀) : B (c x) y = B x (c y) := by
    have hSkewB := hBAlt.neg (c y) x
    change -B (c y) x = B x (c y) at hSkewB
    rw [hCompare] at hSkewB
    exact (hCompare x y).trans ((LinearMap.IsAlt.neg hFAlt y x).symm.trans hSkewB)
  have hAdjPow (j : ℕ) : ∀ x y : M₀, B ((c ^ j) x) y = B x ((c ^ j) y) := by
    induction j with
    | zero => intro x y; rfl
    | succ j ih =>
      intro x y
      calc
        B ((c ^ (j + 1)) x) y = B (c ((c ^ j) x)) y := by rw [pow_succ']; rfl
        _ = B ((c ^ j) x) (c y) := hAdj _ _
        _ = B x ((c ^ j) (c y)) := ih _ _
        _ = B x ((c ^ (j + 1)) y) := by rw [pow_succ]; rfl
  have hPowAction (j : ℕ) (g : C) (x : M₀) :
      (c ^ j) (ρ g x) = ρ g ((c ^ j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ']
      change c ((c ^ j) (ρ g x)) = ρ g (c ((c ^ j) x))
      rw [ih, hcAction]
  refine ⟨U, ?_, ?_, ?_⟩
  · intro g x
    rw [hU, hU]
    exact hPowAction k g x
  · intro x y
    rw [hU, hU, ← hCompare, ← hAdjPow k, hCorrectEnd]
  · intro x hx
    have hFix (j : ℕ) : (c ^ j) x = x := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ']
        change c ((c ^ j) x) = x
        rw [ih, hcFix x hx]
    exact (hU x).trans (hFix k)


private theorem exists_equivariant_isometry_joining_invariant_of_cyclic_primePower
    (p a : ℕ) [Fact p.Prime] {C M₀ ι : Type*} [CommGroup C] [Finite C]
    [AddCommGroup M₀] [Module (ZMod p) M₀] [Finite ι]
    (hCard : Nat.card C = p ^ a)
    (ρ : Representation (ZMod p) C M₀)
    (reg : (Representation.free (ZMod p) C ι).Equiv ρ)
    (B : M₀ ≃ₗ[ZMod p] Module.Dual (ZMod p) M₀) (hAlt : B.toLinearMap.IsAlt)
    (hAction : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hTwo : IsUnit (2 : ZMod p))
    (x y : M₀) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : M₀ ≃ₗ[ZMod p] M₀, (∀ g z, U (ρ g z) = ρ g (U z)) ∧
      (∀ z t, B (U z) (U t) = B z t) ∧ U x = y := by
  classical
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨e, he⟩ := regularFunctionCoordinates ρ reg
  let B' : (C → ι → ZMod p) ≃ₗ[ZMod p] Module.Dual (ZMod p) (C → ι → ZMod p) :=
    e.trans (B.trans e.dualMap)
  have hAlt' : B'.toLinearMap.IsAlt := fun z => hAlt (e z)
  have hAction' (g : C) (z t : C → ι → ZMod p) :
      B' (fun u => z (g⁻¹ * u)) (fun u => t (g⁻¹ * u)) = B' z t := by
    change B (e (fun u => z (g⁻¹ * u))) (e (fun u => t (g⁻¹ * u))) = B (e z) (e t)
    rw [he, he]
    exact hAction g (e z) (e t)
  obtain ⟨b, hb, hFormula⟩ := exists_perfect_constantCoefficientForm B' hAlt' hAction' hTwo
  have hShift (g : C) (z : M₀) :
      e.symm (ρ g z) = fun t => e.symm z (g⁻¹ * t) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hConst (z : M₀) (hz : ∀ g, ρ g z = z) (t : C) :
      e.symm z t = e.symm z 1 := by
    have h := congrFun (hShift t z) t
    change e.symm (ρ t z) t = e.symm z (t⁻¹ * t) at h
    rw [hz, inv_mul_cancel] at h
    exact h
  have hCoordinates (z : M₀) (hz : ∀ g, ρ g z = z) :
      e (fun _ => e.symm z 1) = z :=
    e.toEquiv.eq_symm_apply.mp (funext fun t => (hConst z hz t).symm)
  have hNonzero (z : M₀) (hz : ∀ g, ρ g z = z) (hz0 : z ≠ 0) :
      e.symm z 1 ≠ 0 := by
    intro h
    apply hz0
    rw [← hCoordinates z hz, h]
    exact e.map_zero
  obtain ⟨T, hT, hxy⟩ := exists_isometry_joining_primitive_of_isLocalRing
    b hb (e.symm x 1) (e.symm y 1)
    (Module.Projective.exists_dual_eq_one (ZMod p) (hNonzero x hX hx))
    (Module.Projective.exists_dual_eq_one (ZMod p) (hNonzero y hY hy))
  let L : M₀ ≃ₗ[ZMod p] M₀ :=
    (e.symm.trans (LinearEquiv.piCongrRight fun _ : C => T)).trans e
  have hL (z : C → ι → ZMod p) : L (e z) = e (fun t => T (z t)) := by
    change e (fun t => T (e.symm (e z) t)) = e (fun t => T (z t))
    rw [e.symm_apply_apply]
  have hLAction (g : C) (z : M₀) : L (ρ g z) = ρ g (L z) := by
    change e (fun t => T (e.symm (ρ g z) t)) = ρ g (e (fun t => T (e.symm z t)))
    rw [hShift, ← he]
  have hLxy : L x = y := by
    rw [← hCoordinates x hX, hL, hxy]
    exact hCoordinates y hY
  let F : LinearMap.BilinForm (ZMod p) M₀ :=
    B.toLinearMap.compl₁₂ L.toLinearMap L.toLinearMap
  have hFAlt : F.IsAlt := fun z => hAlt (L z)
  have hFAction (g : C) (z t : M₀) : F (ρ g z) (ρ g t) = F z t := by
    change B (L (ρ g z)) (L (ρ g t)) = B (L z) (L t)
    rw [hLAction, hLAction]
    exact hAction g (L z) (L t)
  have hMatch (z : M₀) (hz : ∀ g, ρ g z = z) : F z = B z := by
    apply LinearMap.ext
    intro t
    obtain ⟨t, rfl⟩ := e.surjective t
    change B (L z) (L (e t)) = B z (e t)
    rw [← hCoordinates z hz, hL, hL]
    change B' (fun _ => T (e.symm z 1)) (fun g => T (t g)) =
      B' (fun _ => e.symm z 1) t
    rw [hFormula, hFormula]
    exact Finset.sum_congr rfl fun g _ => hT (e.symm z 1) (t g)
  obtain ⟨U, hUAction, hUForm, hUFix⟩ :=
    exists_equivariant_isometry_of_cyclic_regular_agreement p a hCard ρ reg
      B F hAlt hFAlt hAction hFAction hMatch hTwo
  refine ⟨U.trans L, ?_, ?_, ?_⟩
  · intro g z
    change L (U (ρ g z)) = ρ g (L (U z))
    rw [hUAction, hLAction]
  · intro z t
    exact hUForm z t
  · change L (U x) = y
    rw [hUFix x hX]
    exact hLxy

private theorem exists_quotientToInvariants_regularEquiv
    {R₀ : Type*} [CommRing R₀] {G₀ M₀ ι : Type*} [Group G₀] [Finite G₀]
    [AddCommGroup M₀] [Module R₀ M₀] [Finite ι]
    (ρ : Representation R₀ G₀ M₀) (e : (G₀ → ι → R₀) ≃ₗ[R₀] M₀)
    (he : ∀ g (f : G₀ → ι → R₀), e (fun t => f (g⁻¹ * t)) = ρ g (e f))
    (N : Subgroup G₀) [N.Normal] :
    Nonempty ((Representation.free R₀ (G₀ ⧸ N) ι).Equiv (ρ.quotientToInvariants N)) := by
  classical
  let Q := G₀ ⧸ N
  let q : G₀ →* Q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let V := Representation.invariants (ρ.comp N.subtype)
  let ρQ : Representation R₀ Q V := ρ.quotientToInvariants N
  have hShift (g : G₀) (z : M₀) :
      e.symm (ρ g z) = fun t => e.symm z (g⁻¹ * t) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let fMap : (Q → ι → R₀) →ₗ[R₀] M₀ :=
    e.toLinearMap.comp (LinearMap.funLeft R₀ (ι → R₀) q)
  have hMap (f : Q → ι → R₀) : fMap f ∈ V := by
    intro n
    change ρ n.val (e (fun t => f (q t))) = e (fun t => f (q t))
    rw [← he]
    apply congrArg e
    funext t
    have hn : q n.val = 1 := (QuotientGroup.eq_one_iff n.val).mpr n.property
    rw [map_mul, map_inv, hn, inv_one, one_mul]
  let fN : (Q → ι → R₀) →ₗ[R₀] V := fMap.codRestrict V hMap
  have hInj : Function.Injective fN := by
    intro f g h
    have hValue := congrArg Subtype.val h
    apply LinearMap.funLeft_injective_of_surjective R₀ (ι → R₀) q hq
    exact e.injective hValue
  have hSurj : Function.Surjective fN := by
    intro v
    have hFactor : (e.symm v.val).FactorsThrough q := by
      intro a b hab
      have hQuotient : (a : G₀ ⧸ N) = (b : G₀ ⧸ N) := hab
      have hn : a / b ∈ N := QuotientGroup.eq_iff_div_mem.mp hQuotient
      have hv : ρ (a / b) v.val = v.val := v.property ⟨a / b, hn⟩
      have h := congrFun (hShift (a / b) v.val) a
      change e.symm (ρ (a / b) v.val) a = e.symm v.val ((a / b)⁻¹ * a) at h
      rw [hv, inv_div, div_mul_cancel] at h
      exact h
    obtain ⟨f, hf⟩ := (Function.factorsThrough_iff (e.symm v.val)).mp hFactor
    refine ⟨f, Subtype.ext ?_⟩
    change e (f ∘ q) = v.val
    rw [← hf, e.apply_symm_apply]
  let cQ : (Q → ι → R₀) ≃ₗ[R₀] V := LinearEquiv.ofBijective fN ⟨hInj, hSurj⟩
  have hcQ (g : G₀) (f : Q → ι → R₀) :
      cQ (fun t => f ((q g)⁻¹ * t)) = ρQ (q g) (cQ f) := by
    apply Subtype.ext
    change e (fun t => f ((q g)⁻¹ * q t)) = ρ g (e (fun t => f (q t)))
    rw [← he]
    apply congrArg e
    funext t
    rw [map_mul, map_inv]
  obtain ⟨c₀, hc₀⟩ := regularFunctionCoordinates (Representation.free R₀ Q ι)
    (Representation.Equiv.refl (Representation.free R₀ Q ι))
  refine ⟨Representation.Equiv.mk (c₀.symm.trans cQ) ?_⟩
  intro δ
  apply LinearMap.ext
  intro z
  obtain ⟨g, rfl⟩ := hq δ
  obtain ⟨f, rfl⟩ := c₀.surjective z
  change cQ (c₀.symm (Representation.free R₀ Q ι (q g) (c₀ f))) =
    ρQ (q g) (cQ (c₀.symm (c₀ f)))
  rw [← hc₀, c₀.symm_apply_apply, c₀.symm_apply_apply]
  exact hcQ g f

private theorem exists_equivariant_isometry_joining_invariant_of_trivial_twist_normal_cyclic
    (p a : ℕ) [Fact p.Prime] {G₀ M₀ ι : Type*} [Group G₀] [Finite G₀]
    [AddCommGroup M₀] [Module (ZMod p) M₀] [Finite ι]
    (ρ : Representation (ZMod p) G₀ M₀)
    (reg : (Representation.free (ZMod p) G₀ ι).Equiv ρ)
    (N : Subgroup G₀) [N.Normal] [Fintype N] [IsCyclic (G₀ ⧸ N)]
    (hN : IsUnit (Fintype.card N : ZMod p)) (hCard : Nat.card (G₀ ⧸ N) = p ^ a)
    (B : M₀ ≃ₗ[ZMod p] Module.Dual (ZMod p) M₀) (hAlt : B.toLinearMap.IsAlt)
    (hAction : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hTwo : IsUnit (2 : ZMod p))
    (x y : M₀) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : M₀ ≃ₗ[ZMod p] M₀, (∀ g z, U (ρ g z) = ρ g (U z)) ∧
      (∀ z t, B (U z) (U t) = B z t) ∧ U x = y := by
  classical
  let k := ZMod p
  let C := G₀ ⧸ N
  let : CommGroup C := IsCyclic.commGroup
  let q : G₀ →* C := QuotientGroup.mk' N
  let V := Representation.invariants (ρ.comp N.subtype)
  let ρC : Representation k C V := ρ.quotientToInvariants N
  let τ : G₀ →* M₀ ≃ₗ[k] M₀ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k M₀).toMonoidHom.comp ρ.asGroupHom
  obtain ⟨P, hPInv, hPAction, hPOn, hFormula⟩ := exists_normal_inertia_projection τ N hN
  have hPFixed (v : V) : P v.val = v.val := hPOn v.val v.property
  let P₀ : M₀ →ₗ[k] V := P.codRestrict V (fun z n => hPInv n z)
  have hP₀Fixed (v : V) : P₀ v.val = v := Subtype.ext (hPFixed v)
  have hAdj (z t : M₀) : B (P z) t = B z (P t) := by
    simp only [hFormula, map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul]
    apply congrArg ((↑hN.unit⁻¹ : k) * ·)
    apply Fintype.sum_equiv (Equiv.inv N)
    intro n
    have h := hAction n.val z (ρ n.val⁻¹ t)
    have hInv : ρ n.val (ρ n.val⁻¹ t) = t := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hInv] at h
    exact h
  have hPairFixed (v : V) (z : M₀) : B v.val (P z) = B v.val z := by
    rw [← hAdj, hPFixed]
  let b₀ : LinearMap.BilinForm k V := LinearMap.BilinForm.restrict B.toLinearMap V
  have hInj : Function.Injective b₀ := by
    intro v w h
    apply Subtype.ext
    apply B.injective
    apply LinearMap.ext
    intro z
    rw [← hPairFixed v z, ← hPairFixed w z]
    exact DFunLike.congr_fun h (P₀ z)
  have hSurj : Function.Surjective b₀ := by
    intro f
    refine ⟨P₀ (B.symm (f.comp P₀)), ?_⟩
    apply LinearMap.ext
    intro v
    change B (P (B.symm (f.comp P₀))) v.val = f v
    rw [hAdj, hPFixed, B.apply_symm_apply]
    change f (P₀ v.val) = f v
    rw [hP₀Fixed]
  let b : V ≃ₗ[k] Module.Dual k V := LinearEquiv.ofBijective b₀ ⟨hInj, hSurj⟩
  have hb (v w : V) : b v w = B v.val w.val := rfl
  have hbAlt : b.toLinearMap.IsAlt := fun v => hAlt v.val
  have hCAction (δ : C) (v w : V) : b (ρC δ v) (ρC δ w) = b v w := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N δ
    exact hAction g v.val w.val
  obtain ⟨e, he⟩ := regularFunctionCoordinates ρ reg
  let : Finite M₀ := Finite.of_equiv (G₀ → ι → k) e.toEquiv
  obtain ⟨regC⟩ := exists_quotientToInvariants_regularEquiv ρ e he N
  let x₀ : V := ⟨x, fun n => hX n.val⟩
  let y₀ : V := ⟨y, fun n => hY n.val⟩
  have hx₀ : x₀ ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hy₀ : y₀ ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have hXC (δ : C) : ρC δ x₀ = x₀ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N δ
    exact Subtype.ext (hX g)
  have hYC (δ : C) : ρC δ y₀ = y₀ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N δ
    exact Subtype.ext (hY g)
  obtain ⟨U, hUAction, hUForm, hUxy⟩ :=
    exists_equivariant_isometry_joining_invariant_of_cyclic_primePower p a
      hCard ρC regC b hbAlt hCAction hTwo x₀ y₀ hx₀ hy₀ hXC hYC
  let L : Module.End k M₀ := V.subtype.comp (U.toLinearMap.comp P₀) + (LinearMap.id - P)
  have hL (z : M₀) : L z = (U (P₀ z)).val + (z - P z) := rfl
  have hPAction' (g : G₀) (z : M₀) : P (ρ g z) = ρ g (P z) := hPAction g z
  have hP₀Action (g : G₀) (z : M₀) : P₀ (ρ g z) = ρC (q g) (P₀ z) :=
    Subtype.ext (hPAction' g z)
  have hLAction (g : G₀) (z : M₀) : L (ρ g z) = ρ g (L z) := by
    rw [hL, hL, hP₀Action, hUAction]
    change ρ g (U (P₀ z)).val + (ρ g z - P (ρ g z)) =
      ρ g ((U (P₀ z)).val + (z - P z))
    rw [map_add, map_sub, hPAction']
  have hOrth (v : V) (z : M₀) : B v.val (z - P z) = 0 := by
    rw [map_sub, hPairFixed, sub_self]
  have hOrth' (z : M₀) (v : V) : B (z - P z) v.val = 0 :=
    (hAlt.neg v.val (z - P z)).symm.trans
      ((congrArg Neg.neg (hOrth v z)).trans (neg_zero : -(0 : k) = 0))
  have hComplement (z t : M₀) :
      B (z - P z) (t - P t) = B z t - B (P z) (P t) := by
    have hPz : P (P z) = P z := hPFixed (P₀ z)
    have hCross : B (P z) t = B (P z) (P t) := by rw [← hAdj, hPz]
    simp only [map_sub, LinearMap.sub_apply]
    rw [← hAdj, hCross]
    ring
  have hLForm (z t : M₀) : B (L z) (L t) = B z t := by
    simp only [hL, map_add, LinearMap.add_apply]
    rw [hOrth, hOrth', add_zero, zero_add]
    rw [← hb, hUForm, hb, hComplement]
    change B (P z) (P t) + (B z t - B (P z) (P t)) = B z t
    abel
  have hLInj : Function.Injective L := by
    intro z t h
    apply B.injective
    apply LinearMap.ext
    intro w
    rw [← hLForm z w, ← hLForm t w, h]
  let E : M₀ ≃ₗ[k] M₀ :=
    LinearEquiv.ofBijective L ⟨hLInj, Finite.surjective_of_injective hLInj⟩
  refine ⟨E, hLAction, hLForm, ?_⟩
  change L x = y
  rw [hL, hP₀Fixed x₀, hPFixed x₀, sub_self, add_zero]
  exact congrArg Subtype.val hUxy

/-- The original regular pairing admits an equivariant isometry carrying
either specified invariant nonzero vector to the other. The normal prime-to-`p`
subgroup and its cyclic prime-power quotient handle both values of the
original pairing character on that subgroup. -/
theorem exists_equivariant_isometry_joining_invariant_of_normal_cyclic_quotient
    (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {G₀ M₀ ι : Type*} [Group G₀] [Finite G₀]
    [AddCommGroup M₀] [Module (ZMod p) M₀] [Finite ι]
    (ρ : Representation (ZMod p) G₀ M₀)
    (reg : (Representation.free (ZMod p) G₀ ι).Equiv ρ)
    (N : Subgroup G₀) [N.Normal] [IsCyclic (G₀ ⧸ N)]
    (hN : Nat.Coprime p (Nat.card N)) (hCard : Nat.card (G₀ ⧸ N) = p ^ a)
    (η : G₀ →* (ZMod p)ˣ)
    (B : M₀ ≃ₗ[ZMod p] Module.Dual (ZMod p) M₀) (hAlt : B.toLinearMap.IsAlt)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod p) * B x y)
    (x y : M₀) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : ρ.Equiv ρ, (∀ z t, B (U z) (U t) = B z t) ∧ U x = y := by
  classical
  let : Fintype N := Fintype.ofFinite N
  have hp : p.Prime := Fact.out
  have hNUnit : IsUnit (Fintype.card N : ZMod p) := by
    apply (ZMod.isUnit_iff_coprime _ p).mpr
    simpa only [Nat.card_eq_fintype_card] using hN.symm
  let τ : G₀ →* M₀ ≃ₗ[ZMod p] M₀ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) M₀).toMonoidHom.comp
      ρ.asGroupHom
  have hτ (g : G₀) (z : M₀) : τ g z = ρ g z := rfl
  obtain ⟨e, he⟩ := regularFunctionCoordinates ρ reg
  by_cases hNontrivial : ∃ n : N, (η n.val : ZMod p) ≠ 1
  · obtain ⟨U, hUAction, hUForm, hUxy⟩ :=
      exists_equivariant_isometry_joining_invariant_of_nontrivial_inertia
        τ e (fun g f => (he g f).trans (hτ g (e f)).symm) N
        (isUnit_iff_ne_zero.mp hNUnit) η hNontrivial B hAlt
        (fun g z t => by simpa only [hτ] using hB g z t) x y hx hy
        (fun g => (hτ g x).trans (hX g)) (fun g => (hτ g y).trans (hY g))
    exact ⟨Representation.Equiv.mk U (fun g => LinearMap.ext (hUAction g)), hUForm, hUxy⟩
  have hηN (n : N) : (η n.val : ZMod p) = 1 := by
    by_contra h
    exact hNontrivial ⟨n, h⟩
  have hη (g : G₀) : (η g : ZMod p) = 1 := by
    have hMem : g ^ (p ^ a) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      calc
        (QuotientGroup.mk' N) (g ^ (p ^ a)) =
            ((QuotientGroup.mk' N) g) ^ (p ^ a) := map_pow _ _ _
        _ = 1 := by rw [← hCard, pow_card_eq_one']
    have hPow : (η g : ZMod p) ^ (p ^ a) = 1 := by
      simpa only [map_pow, Units.val_pow_eq_pow_val] using hηN ⟨g ^ (p ^ a), hMem⟩
    have hZero : ((η g : ZMod p) - 1) ^ (p ^ a) = 0 := by
      rw [sub_pow_char_pow, hPow, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hZero)
  have hTwo : IsUnit (2 : ZMod p) := by
    apply (ZMod.isUnit_iff_coprime 2 p).mpr
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact hp.ne_one h
    · exact hp2 h
  obtain ⟨U, hUAction, hUForm, hUxy⟩ :=
    exists_equivariant_isometry_joining_invariant_of_trivial_twist_normal_cyclic
      p a ρ reg N hNUnit hCard B hAlt
      (fun g z t => by rw [hB, hη, one_mul]) hTwo x y hx hy hX hY
  exact ⟨Representation.Equiv.mk U (fun g => LinearMap.ext (hUAction g)), hUForm, hUxy⟩

end ProCGroups.FiniteAlgebra
