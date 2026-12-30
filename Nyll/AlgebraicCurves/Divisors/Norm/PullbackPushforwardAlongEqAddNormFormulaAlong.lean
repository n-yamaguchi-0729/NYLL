/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
import Nyll.AlgebraicCurves.Divisors.Norm.PullbackPushforwardAlongEqAddAdjoinEqTop
import StacksFrontier.RingTheory.Norm.BaseChangeProduct

/-!
# Norm comparison on a two-component base change

A separating element in the tensor product lets us correct one component
without changing the other. After identifying the norm, approximate an
arbitrary divisor on the single fibre needed for each coefficient.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_pullbackAlong_pushforwardAlong_eq_add_of_normFormulaAlong

noncomputable section

open _root_.AlgebraicCurve
open _root_.TensorProduct

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace BaseChangeTwo

section Along

variable {K A B C : Type*} [Field K] [Field A] [Field B] [Field C]
  [Algebra K A] [Algebra K B] [Algebra K C]

theorem isIntegral_comp {f : A →ₐ[K] B} {g : B →ₐ[K] C} (hf : f.toRingHom.IsIntegral)
    (hg : g.toRingHom.IsIntegral) : (g.comp f).toRingHom.IsIntegral :=
  RingHom.IsIntegral.trans _ _ hf hg

theorem restrictAlong_restrictAlong (f : A →ₐ[K] B) (g : B →ₐ[K] C)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hgf : (g.comp f).toRingHom.IsIntegral) (w : Place K C) :
    (w.restrictAlong g hg).restrictAlong f hf = w.restrictAlong (g.comp f) hgf :=
  Place.restrictAlong_restrictAlong f g hf hg hgf w

theorem pushforwardAlong_apply [DecidableEq (Place K A)] (f : A →ₐ[K] B)
    (hf : f.toRingHom.IsIntegral) (E : Divisor K B) (v : Place K A) :
    Divisor.pushforwardAlong f hf E v =
      ∑ w ∈ E.support, if w.restrictAlong f hf = v then E w * (w.inertiaDegAlong f hf : ℤ) else 0
        := by
  let : Algebra A B := algebraAlong f
  have : IsScalarTower K A B := isScalarTower_along f
  have : Algebra.IsIntegral A B := isIntegral_along f hf
  exact Divisor.pushforward_apply E v

private theorem zero_push (f : A →ₐ[K] B) (hf : f.toRingHom.IsIntegral)
    (D : Divisor K B) (v : Place K A)
    (off : ∀ w : Place K B, w.restrictAlong f hf = v → D w = 0) :
    Divisor.pushforwardAlong f hf D v = 0 := by
  classical
  let : Algebra A B := algebraAlong f
  have : IsScalarTower K A B := isScalarTower_along f
  have : Algebra.IsIntegral A B := isIntegral_along f hf
  apply Finsupp.notMem_support_iff.mp
  intro hv
  obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp (Divisor.support_pushforward_subset (F := A) D hv)
  exact Finsupp.mem_support_iff.mp hw (off w eq)

theorem pullbackAlong_apply_eq_ord [HasPrincipalDivisors K B] (f : A →ₐ[K] B)
    (hf : f.toRingHom.IsIntegral) {a : A} {D : Divisor K A}
    (hD : ∀ v : Place K A, D v = v.ord a) (w : Place K B) :
    Divisor.pullbackAlong f hf D w = w.ord (f a) := by
  let : Algebra A B := algebraAlong f
  have : IsScalarTower K A B := isScalarTower_along f
  have : Algebra.IsIntegral A B := isIntegral_along f hf
  exact Divisor.pullback_apply_eq_ord hD w

theorem pushforwardAlong_apply_eq_ord (f : A →ₐ[K] B) (hf : f.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hN : NormFormulaAlong K f hfin) {b : B} (hb : b ≠ 0)
    {E : Divisor K B} (hE : ∀ w : Place K B, E w = w.ord b) (v : Place K A) :
    Divisor.pushforwardAlong f hf E v = v.ord (letI := algebraAlong f; Algebra.norm A b) := by
  exact hN b hb E hE v

theorem norm_along_ne_zero (f : A →ₐ[K] B) (hfin : FiniteAlong K f) {b : B} (hb : b ≠ 0) :
    (letI := algebraAlong f; Algebra.norm A b) ≠ 0 := by
  let : Algebra A B := algebraAlong f
  have : FiniteDimensional A B := hfin
  exact ((isUnit_iff_ne_zero.mpr hb).map (Algebra.norm A)).ne_zero

end Along

section Local

variable {K F F₁ F₂ Z : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field Z]
  [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K Z]

theorem pullbackAlong_pushforwardAlong_apply_eq_zero [HasPrincipalDivisors K F₁]
    (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂)
    (hφ : φ.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral)
    (D : Divisor K F₂) (w₁ : Place K F₁)
    (hD : ∀ v : Place K F₂, v.restrictAlong ψ' hψ' = w₁.restrictAlong φ hφ → D v = 0) :
    Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong ψ' hψ' D) w₁ = 0 := by
  exact Divisor.pullbackAlong_apply_eq_zero (zero_push ψ' hψ' D _ hD)

theorem pushforwardAlong_pullbackAlong_apply_eq_zero [HasPrincipalDivisors K Z]
    (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂) (u : F₁ →ₐ[K] Z) (u' : F₂ →ₐ[K] Z)
    (hsq : u.comp φ = u'.comp ψ')
    (hφ : φ.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral)
    (hu : u.toRingHom.IsIntegral) (hu' : u'.toRingHom.IsIntegral)
    (D : Divisor K F₂) (w₁ : Place K F₁)
    (hD : ∀ v : Place K F₂, v.restrictAlong ψ' hψ' = w₁.restrictAlong φ hφ → D v = 0) :
    Divisor.pushforwardAlong u hu (Divisor.pullbackAlong u' hu' D) w₁ = 0 := by
  apply zero_push
  intro z above
  apply Divisor.pullbackAlong_apply_eq_zero
  apply hD
  subst w₁
  exact (Place.restrictAlong_restrictAlong ψ' u' hψ' hu' (isIntegral_comp hψ' hu') z).trans
    ((Place.restrictAlong_congr hsq (isIntegral_comp hφ hu) (isIntegral_comp hψ' hu') z).symm.trans
      (Place.restrictAlong_restrictAlong φ u hφ hu (isIntegral_comp hφ hu) z).symm)

end Local

section Gen

variable {K F₁ Z : Type*} [Field K] [Field F₁] [Field Z] [Algebra K F₁] [Algebra K Z]

theorem subalgebra_eq_top_of_adjoin_eq_top (u : F₁ →ₐ[K] Z) (hufin : FiniteAlong K u)
    (S : Set Z) (hgen : IntermediateField.adjoin K (Set.range u ∪ S) = ⊤)
    (T : letI := algebraAlong u; Subalgebra F₁ Z) (hT : S ⊆ (T : Set Z)) :
    T = ⊤ := by
  let : Algebra F₁ Z := algebraAlong u
  have : IsScalarTower K F₁ Z := isScalarTower_along u
  have : FiniteDimensional F₁ Z := hufin
  have full : Algebra.adjoin F₁ (Set.range u ∪ S) = ⊤ :=
    open Divisor_pullbackAlong_pushforwardAlong_eq_add_of_adjoin_eq_top in
      X2Glue.algebra_adjoin_eq_top_of_intermediateField hgen
  apply top_unique
  rw [← full]
  refine Algebra.adjoin_le fun z hz => ?_
  rcases hz with ⟨a, rfl⟩ | hz
  · exact T.algebraMap_mem a
  · exact hT hz

end Gen

section Tensor

variable {K F F₁ F₂ Z Z' : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field Z] [Field Z']
  [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K Z] [Algebra K Z']


private theorem onto_product {R L X Y : Type*} [Field R] [CommRing L] [Field X] [Field Y]
    [Algebra R L] [Algebra R X] [Algebra R Y] (p : L →ₐ[R] X × Y)
    (first : ∀ x, ∃ l, (p l).1 = x) (second : ∀ y, ∃ l, (p l).2 = y)
    (d : L) (nz : (p d).1 ≠ 0) (zero : (p d).2 = 0) : Function.Surjective p := by
  rintro ⟨x, y⟩
  obtain ⟨l, hl⟩ := second y
  obtain ⟨r, hr⟩ := first ((x - (p l).1) / (p d).1)
  refine ⟨r * d + l, ?_⟩
  rw [map_add, map_mul]
  apply Prod.ext
  · change (p r).1 * (p d).1 + (p l).1 = x
    rw [hr, div_mul_cancel₀ _ nz, sub_add_cancel]
  · change (p r).2 * (p d).2 + (p l).2 = y
    rw [zero, mul_zero, zero_add, hl]

theorem map_norm_eq_norm_mul_norm
    (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂)
    (u : F₁ →ₐ[K] Z) (u' : F₂ →ₐ[K] Z) (s : F₁ →ₐ[K] Z') (s' : F₂ →ₐ[K] Z')
    (hsq : u.comp φ = u'.comp ψ') (hsq' : s.comp φ = s'.comp ψ')
    (hψ'fin : FiniteAlong K ψ') (hufin : FiniteAlong K u) (hsfin : FiniteAlong K s)
    (hgen : IntermediateField.adjoin K (Set.range u ∪ Set.range u') = ⊤)
    (hgen' : IntermediateField.adjoin K (Set.range s ∪ Set.range s') = ⊤)
    (hdeg : finrankAlong K u + finrankAlong K s = finrankAlong K ψ')
    (hne : ∃ (a : F₁) (b : F₂), s a = s' b ∧ u a ≠ u' b) (g : F₂) :
    φ (letI := algebraAlong ψ'; Algebra.norm F g) =
      (letI := algebraAlong u; Algebra.norm F₁ (u' g)) *
        (letI := algebraAlong s; Algebra.norm F₁ (s' g)) := by
  let : Algebra F F₂ := algebraAlong ψ'
  let : Algebra F F₁ := algebraAlong φ
  have : FiniteDimensional F F₂ := hψ'fin
  let : Algebra F₁ Z := algebraAlong u
  let : Algebra F₂ Z := algebraAlong u'
  let : Algebra F Z := algebraAlong (u.comp φ)
  have : IsScalarTower F F₁ Z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F₂ Z := IsScalarTower.of_algebraMap_eq fun x => AlgHom.congr_fun hsq x
  have : FiniteDimensional F₁ Z := hufin
  let : Algebra F₁ Z' := algebraAlong s
  let : Algebra F₂ Z' := algebraAlong s'
  let : Algebra F Z' := algebraAlong (s.comp φ)
  have : IsScalarTower F F₁ Z' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F₂ Z' := IsScalarTower.of_algebraMap_eq fun x => AlgHom.congr_fun hsq' x
  have : FiniteDimensional F₁ Z' := hsfin
  let pair := (IsScalarTower.toAlgHom F F₂ Z).prod (IsScalarTower.toAlgHom F F₂ Z')
  let p : F₁ ⊗[F] F₂ →ₐ[F₁] Z × Z' :=
    Algebra.TensorProduct.lift (Algebra.ofId F₁ _) pair fun _ _ => Commute.all _ _
  have right (x : F₂) : p (1 ⊗ₜ[F] x) = (u' x, s' x) := by
    unfold p
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] ; rfl
  have left (a : F₁) : p (a ⊗ₜ[F] 1) = (u a, s a) := p.commutes a
  let P := (AlgHom.fst F₁ Z Z').comp p
  let Q := (AlgHom.snd F₁ Z Z').comp p
  have fst : P.range = ⊤ := by
    apply subalgebra_eq_top_of_adjoin_eq_top u hufin (Set.range u') hgen
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[F] x, congrArg Prod.fst (right x)⟩
  have snd : Q.range = ⊤ := by
    apply subalgebra_eq_top_of_adjoin_eq_top s hsfin (Set.range s') hgen'
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[F] x, congrArg Prod.snd (right x)⟩
  obtain ⟨a, b, same, diff⟩ := hne
  have onto : Function.Surjective p := by
    apply onto_product p (fun x => show x ∈ P.range by rw [fst]; exact Algebra.mem_top)
      (fun y => show y ∈ Q.range by rw [snd]; exact Algebra.mem_top)
      (a ⊗ₜ[F] 1 - 1 ⊗ₜ[F] b)
    · rw [map_sub, left, right]
      exact sub_ne_zero.mpr diff
    · rw [map_sub, left, right]
      exact sub_eq_zero.mpr same
  have dim : Module.finrank F₁ (F₁ ⊗[F] F₂) = Module.finrank F₁ (Z × Z') := by
    rw [Module.finrank_prod, Module.finrank_baseChange]
    exact hdeg.symm
  let iso := AlgEquiv.ofBijective p
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := p.toLinearMap)).mpr
      onto, onto⟩
  change algebraMap F F₁ (Algebra.norm F g) =
    Algebra.norm F₁ (u' g) * Algebra.norm F₁ (s' g)
  rw [← Stacks.Norm.norm_tmul_one (A := F₁) g,
    ← Algebra.norm_eq_of_algEquiv iso (1 ⊗ₜ[F] g)]
  change Algebra.norm F₁ (p (1 ⊗ₜ[F] g)) = _
  rw [right, Stacks.Norm.norm_prod_apply]

end Tensor

section Main

variable {K F F₁ F₂ Z Z' : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field Z] [Field Z']
  [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K Z] [Algebra K Z']
  [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K F₂]
  [HasPrincipalDivisors K Z] [HasPrincipalDivisors K Z']
  (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂)
  (u : F₁ →ₐ[K] Z) (u' : F₂ →ₐ[K] Z) (s : F₁ →ₐ[K] Z') (s' : F₂ →ₐ[K] Z')
  (hsq : u.comp φ = u'.comp ψ') (hsq' : s.comp φ = s'.comp ψ')
  (hφ : φ.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral)
  (hu : u.toRingHom.IsIntegral) (hu' : u'.toRingHom.IsIntegral)
  (hs : s.toRingHom.IsIntegral) (hs' : s'.toRingHom.IsIntegral)
  (hψ'fin : FiniteAlong K ψ') (hufin : FiniteAlong K u) (hsfin : FiniteAlong K s)
  (hNψ' : NormFormulaAlong K ψ' hψ'fin) (hNu : NormFormulaAlong K u hufin)
  (hNs : NormFormulaAlong K s hsfin)
  (hgen : IntermediateField.adjoin K (Set.range u ∪ Set.range u') = ⊤)
  (hgen' : IntermediateField.adjoin K (Set.range s ∪ Set.range s') = ⊤)
  (hdeg : finrankAlong K u + finrankAlong K s = finrankAlong K ψ')
  (hne : ∃ (a : F₁) (b : F₂), s a = s' b ∧ u a ≠ u' b)

/-- The composition of the indicated divisor pushforward followed by pullback. -/
def lhs : Divisor K F₂ →+ Divisor K F₁ :=
  (Divisor.pullbackAlong φ hφ).comp (Divisor.pushforwardAlong ψ' hψ')

/-- The sum of the two indicated pullback-then-pushforward maps on divisors. -/
def rhs : Divisor K F₂ →+ Divisor K F₁ :=
  (Divisor.pushforwardAlong u hu).comp (Divisor.pullbackAlong u' hu') +
    (Divisor.pushforwardAlong s hs).comp (Divisor.pullbackAlong s' hs')
omit [HasPrincipalDivisors K F₂] in
include hsq hsq' hψ'fin hufin hsfin hNψ' hNu hNs hgen hgen' hdeg hne in
theorem lhs_eq_rhs_of_forall_eq_ord {g : F₂} (hg : g ≠ 0) {D : Divisor K F₂}
    (hD : ∀ v : Place K F₂, D v = v.ord g) :
    lhs φ ψ' hφ hψ' D = rhs u u' s s' hu hu' hs hs' D := by
  ext v
  change Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong ψ' hψ' D) v =
    (Divisor.pushforwardAlong u hu (Divisor.pullbackAlong u' hu' D) +
      Divisor.pushforwardAlong s hs (Divisor.pullbackAlong s' hs' D)) v
  have l := (map_ne_zero u').mpr hg
  have r := (map_ne_zero s').mpr hg
  rw [add_apply,
    pullbackAlong_apply_eq_ord φ hφ (pushforwardAlong_apply_eq_ord ψ' hψ' hψ'fin hNψ' hg hD),
    pushforwardAlong_apply_eq_ord u hu hufin hNu l (pullbackAlong_apply_eq_ord u' hu' hD),
    pushforwardAlong_apply_eq_ord s hs hsfin hNs r (pullbackAlong_apply_eq_ord s' hs' hD),
    map_norm_eq_norm_mul_norm φ ψ' u u' s s' hsq hsq' hψ'fin hufin hsfin hgen hgen' hdeg hne]
  exact v.ord_mul (norm_along_ne_zero u hufin l) (norm_along_ne_zero s hsfin r)

omit [HasPrincipalDivisors K F₂] in
theorem lhs_apply_eq_zero (D : Divisor K F₂) (w₁ : Place K F₁)
    (hD : ∀ v : Place K F₂, v.restrictAlong ψ' hψ' = w₁.restrictAlong φ hφ → D v = 0) :
    lhs φ ψ' hφ hψ' D w₁ = 0 :=
  pullbackAlong_pushforwardAlong_apply_eq_zero φ ψ' hφ hψ' D w₁ hD
omit [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K F₂] in
include hsq hsq' in
theorem rhs_apply_eq_zero (D : Divisor K F₂) (w₁ : Place K F₁)
    (hD : ∀ v : Place K F₂, v.restrictAlong ψ' hψ' = w₁.restrictAlong φ hφ → D v = 0) :
    rhs u u' s s' hu hu' hs hs' D w₁ = 0 := by
  exact (congrArg₂ (· + ·)
    (pushforwardAlong_pullbackAlong_apply_eq_zero φ ψ' u u' hsq hφ hψ' hu hu' D w₁ hD)
    (pushforwardAlong_pullbackAlong_apply_eq_zero φ ψ' s s' hsq' hφ hψ' hs hs' D w₁ hD)).trans
      (zero_add _)

include hsq hsq' hψ'fin hufin hsfin hNψ' hNu hNs hgen hgen' hdeg hne in
theorem lhs_eq_rhs : lhs φ ψ' hφ hψ' = rhs u u' s s' hu hu' hs hs' := by
  apply AddMonoidHom.ext
  intro D
  ext v
  obtain ⟨g, hg, orders⟩ := Place.exists_forall_ord_eq_finset
    (Place.fiberAlong ψ' hψ' (v.restrictAlong φ hφ)) (fun w => D w)
  obtain ⟨P, hP, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) g hg
  have off (w : Place K F₂) (hw : w.restrictAlong ψ' hψ' = v.restrictAlong φ hφ) :
      (D - P) w = 0 := by
    rw [sub_apply, hP, orders w (Place.mem_fiberAlong.mpr hw), sub_self]
  have left := lhs_apply_eq_zero φ ψ' hφ hψ' (D - P) v off
  have right := rhs_apply_eq_zero φ ψ' u u' s s' hsq hsq' hφ hψ' hu hu' hs hs' (D - P) v off
  rw [map_sub, sub_apply, sub_eq_zero] at left right
  rw [left, right, lhs_eq_rhs_of_forall_eq_ord φ ψ' u u' s s' hsq hsq' hφ hψ' hu hu' hs hs'
    hψ'fin hufin hsfin hNψ' hNu hNs hgen hgen' hdeg hne hg hP]

include hsq hsq' hψ'fin hufin hsfin hNψ' hNu hNs hgen hgen' hdeg hne in
theorem lhs_single_eq_rhs_single (w₂ : Place K F₂) :
    lhs φ ψ' hφ hψ' (Finsupp.single w₂ 1) = rhs u u' s s' hu hu' hs hs' (Finsupp.single w₂ 1) := by
  exact DFunLike.congr_fun (lhs_eq_rhs φ ψ' u u' s s' hsq hsq' hφ hψ' hu hu' hs hs'
    hψ'fin hufin hsfin hNψ' hNu hNs hgen hgen' hdeg hne) _

end Main

end BaseChangeTwo
end AlgebraicCurve

end

open _root_.AlgebraicCurve AlgebraicCurve in
theorem _root_.AlgebraicCurve.Divisor.pullbackAlong_pushforwardAlong_eq_add_of_normFormulaAlong
    {K F F₁ F₂ Z Z' : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field Z] [Field Z']
    [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K Z] [Algebra K Z']
    [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K F₂]
    [HasPrincipalDivisors K Z] [HasPrincipalDivisors K Z']
    (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂)
    (u : F₁ →ₐ[K] Z) (u' : F₂ →ₐ[K] Z) (s : F₁ →ₐ[K] Z') (s' : F₂ →ₐ[K] Z')
    (hsq : u.comp φ = u'.comp ψ') (hsq' : s.comp φ = s'.comp ψ')
    (hφ : φ.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral)
    (hu : u.toRingHom.IsIntegral) (hu' : u'.toRingHom.IsIntegral)
    (hs : s.toRingHom.IsIntegral) (hs' : s'.toRingHom.IsIntegral)
    (hψ'fin : FiniteAlong K ψ') (hufin : FiniteAlong K u) (hsfin : FiniteAlong K s)
    (hNψ' : NormFormulaAlong K ψ' hψ'fin) (hNu : NormFormulaAlong K u hufin)
    (hNs : NormFormulaAlong K s hsfin)
    (hgen : IntermediateField.adjoin K (Set.range u ∪ Set.range u') = ⊤)
    (hgen' : IntermediateField.adjoin K (Set.range s ∪ Set.range s') = ⊤)
    (hdeg : finrankAlong K u + finrankAlong K s = finrankAlong K ψ')
    (hne : ∃ (a : F₁) (b : F₂), s a = s' b ∧ u a ≠ u' b)
    (D : Divisor K F₂) :
    Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong ψ' hψ' D)
      = Divisor.pushforwardAlong u hu (Divisor.pullbackAlong u' hu' D)
        + Divisor.pushforwardAlong s hs (Divisor.pullbackAlong s' hs' D) := by
  exact DFunLike.congr_fun (AlgebraicCurve.BaseChangeTwo.lhs_eq_rhs
    φ ψ' u u' s s' hsq hsq' hφ hψ' hu hu' hs hs'
    hψ'fin hufin hsfin hNψ' hNu hNs hgen hgen' hdeg hne) D

end Divisor_pullbackAlong_pushforwardAlong_eq_add_of_normFormulaAlong
end AlgebraicCurves.Divisors.Proofs
end ProofImplementation
