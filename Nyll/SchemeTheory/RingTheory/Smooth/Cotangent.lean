/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Flat.IdealMapLiftBaseChange

public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
import StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria
import StacksFrontier.RingTheory.NaiveCotangent.JacobiZariskiTor
import StacksFrontier.RingTheory.NaiveCotangent.LciLocalizedInjective
import StacksFrontier.RingTheory.Smooth.Syntomic
import StacksFrontier.RingTheory.Koszul.H1RegularRingEquiv
import StacksFrontier.RingTheory.Koszul.Localization
import StacksFrontier.RingTheory.Koszul.Regular

/-!
# Cotangent homology under flat base change

For arbitrary presentations, use the first Koszul homology of the relations.
Stacks 0666 gives the intersection formula in the composite presentation.
For smooth algebras we can instead use the local complete intersection theorem.
-/

@[expose] public section

universe u v w w'

open Algebra TensorProduct

namespace Algebra.CotangentRelations

section
variable {D : Type*} [CommRing D] {n : ℕ}

/-- Only the upper triangle is needed to express a skew relation in terms of
elementary Koszul boundaries. No assumption on the characteristic is needed. -/
private theorem regular_of_alternating (f : Fin n → D)
    (h : ∀ c : Fin n → D, ∑ j, c j * f j = 0 →
      ∃ d : Fin n → Fin n → D, (∀ j, d j j = 0) ∧ (∀ j l, d j l = -d l j) ∧
        ∀ j, c j = ∑ l, f l * d j l) :
    Koszul.IsH1Regular f := by
  rw [Koszul.isH1Regular_iff_forall]
  intro c hc
  obtain ⟨d, hd, hs, he⟩ := h c hc
  let a := fun i j => if i < j then d i j else 0
  have split (i j : Fin n) : a i j - a j i = d i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [show a i j = d i j from ite_eq_left h, show a j i = 0 from ite_eq_right h.not_gt,
        sub_zero]
    · rw [sub_self, hd]
    · rw [show a j i = d j i from ite_eq_left h, show a i j = 0 from ite_eq_right h.not_gt,
        zero_sub, ← hs]
  have eq : c = ∑ i, ∑ j, a i j • Koszul.trivRel f j i := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Koszul.trivRel_apply, mul_sub,
      mul_ite, mul_zero, Finset.sum_sub_distrib]
    conv_rhs => lhs; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [he, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (f j), ← sub_mul, split]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Koszul.trivRel_mem_relSpan f j i)

/-- At a point off the zero locus a unit coordinate contracts every relation. -/
private theorem regular_of_unit (f : Fin n → D) (i : Fin n) (hi : IsUnit (f i)) :
    Koszul.IsH1Regular f := by
  rw [Koszul.isH1Regular_iff_forall]
  intro c hc
  have eq : f i • c = ∑ j, c j • Koszul.trivRel f i j := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Koszul.trivRel_apply, mul_sub,
      mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [mul_comm (f i)]
    by_cases e : k = i
    · simp only [ite_eq_left e, hc, sub_zero]
    · simp only [ite_eq_right e, Finset.sum_const_zero, sub_zero]
  obtain ⟨a, ha⟩ := hi.exists_left_inv
  have hm : f i • c ∈ Koszul.relSpan f := by
    rw [eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Koszul.trivRel_mem_relSpan f i j)
  simpa only [← mul_smul, ha, one_smul] using (Koszul.relSpan f).smul_mem a hm

private theorem span_get (f : List D) : Ideal.ofList f = Ideal.span (Set.range f.get) := by
  rw [Ideal.ofList]
  apply congrArg Ideal.span
  exact Set.ext fun _ => List.mem_iff_get

private theorem regular_of_local_sequence (f : List D)
    (h : ∀ (m : Ideal D) [m.IsMaximal], Ideal.ofList f ≤ m →
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
        (f.map (algebraMap D (Localization.AtPrime m)))) :
    Koszul.IsH1Regular f.get := by
  apply Koszul.isH1Regular_of_forall_localization_maximal
  intro m hm
  by_cases e : Ideal.ofList f ≤ m
  · apply Koszul.IsKoszulRegular.isH1Regular
    apply (Koszul.isKoszulRegularOn_self_iff _).mp
    apply Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1
    rw [List.ofFn_comp', List.ofFn_get]
    exact h m e
  · rw [span_get, Ideal.span_le, Set.range_subset_iff] at e
    obtain ⟨i, hi⟩ := not_forall.mp e
    exact regular_of_unit _ i ((IsLocalization.AtPrime.isUnit_to_map_iff
      (Localization.AtPrime m) m (f.get i)).mpr hi)

end

section
variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]

/-- A relation in the intersection with the square represents zero after
tensoring over the presentation ring with its quotient. -/
private theorem tensor_vanish (Q : Extension R T) (I : Ideal Q.Ring)
    (eq : I ⊓ Q.ker ^ 2 = I * Q.ker)
    (x : I) (hx : x.val ∈ Q.ker ^ 2) : (1 : T) ⊗ₜ[Q.Ring] x = 0 := by
  have him : x.val ∈ Submodule.map I.subtype (Q.ker • (⊤ : Submodule Q.Ring I)) := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top, Ideal.smul_eq_mul,
      Ideal.mul_comm, ← eq]
    exact ⟨x.property, hx⟩
  obtain ⟨y, hy, hxy⟩ := him
  have hle : Q.ker • (⊤ : Submodule Q.Ring I) ≤
      LinearMap.ker (_root_.TensorProduct.mk Q.Ring T I 1) := by
    apply Submodule.smul_le.mpr
    intro a ha z _
    change (1 : T) ⊗ₜ[Q.Ring] (a • z) = 0
    rw [← _root_.TensorProduct.smul_tmul, Algebra.smul_def,
      show algebraMap Q.Ring T a = 0 from ha, zero_mul, zero_tmul]
  rw [← show y = x from Subtype.ext hxy]
  exact hle hy

omit [IsScalarTower R S T] in
/-- Use the flat extension of the relation ideal to test the original
conormal map on its image ideal. -/
private theorem conormal_injective (P : Extension R S) (Q : Extension R T) (f : P.Hom Q)
    [Algebra P.Ring Q.Ring] [Module.Flat P.Ring Q.Ring]
    (hf : algebraMap P.Ring Q.Ring = f.toRingHom)
    (eq : P.ker.map f.toRingHom ⊓ Q.ker ^ 2 = P.ker.map f.toRingHom * Q.ker) :
    Function.Injective ((Extension.Cotangent.map f).liftBaseChange T) := by
  let _ : Algebra P.Ring T := ((algebraMap S T).comp (algebraMap P.Ring S)).toAlgebra
  have : IsScalarTower P.Ring S T := .of_algebraMap_eq' rfl
  have : IsScalarTower P.Ring Q.Ring T :=
    .of_algebraMap_eq fun x => by rw [hf]; exact (f.algebraMap_toRingHom x).symm
  let I := P.ker.map (algebraMap P.Ring Q.Ring)
  have hI : I ≤ Q.ker := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change algebraMap Q.Ring T (algebraMap P.Ring Q.Ring x) = 0
    rw [hf, f.algebraMap_toRingHom, show algebraMap P.Ring S x = 0 from hx, map_zero]
  let image := LinearEquiv.ofBijective _ (idealMap_liftBaseChange_bijective (S := Q.Ring) P.ker)
  let u := (AlgebraTensorModule.cancelBaseChange P.Ring Q.Ring T T P.ker).symm.trans
    (LinearEquiv.baseChange Q.Ring T _ _ image)
  let v := (AlgebraTensorModule.cancelBaseChange P.Ring S T T P.ker).symm.trans
    (LinearEquiv.baseChange S T _ _ P.cotangentEquiv)
  let F := (Extension.Cotangent.map f).liftBaseChange T
  let G := (Extension.Cotangent.mk ∘ₗ Submodule.inclusion hI).liftBaseChange T
  have commute : F.comp v.toLinearMap = G.comp u.toLinearMap := by
    refine AlgebraTensorModule.ext fun a x => ?_
    simp only [F, G, u, v, image, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
      Extension.cotangentEquiv_tmul, one_smul, LinearMap.liftBaseChange_tmul,
      Extension.Cotangent.map_mk, LinearEquiv.ofBijective_apply]
    change a • Extension.Cotangent.mk (P := Q) _ = a • Extension.Cotangent.mk (P := Q) _
    congr 2
    apply Subtype.ext
    simp only [Submodule.inclusion_apply, Algebra.idealMap_apply_coe, hf,
      Extension.Hom.toAlgHom_apply]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨y, rfl⟩ := v.surjective z
  have hz' : G (u y) = 0 := (DFunLike.congr_fun commute y).symm.trans hz
  have hg : ∀ t, G t = 0 → t = 0 := by
    intro t ht
    obtain ⟨i, rfl⟩ := _root_.TensorProduct.mk_surjective Q.Ring I T Q.algebraMap_surjective t
    apply tensor_vanish Q I (by unfold I; rw [hf]; exact eq)
    change G ((1 : T) ⊗ₜ[Q.Ring] i) = 0 at ht
    simpa only [G, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Extension.Cotangent.mk_eq_zero_iff, Submodule.inclusion_apply] using ht
  have hy := u.injective ((hg _ hz').trans (map_zero u).symm)
  rw [hy, map_zero]

/-- Pull a given Koszul sequence back through a surjection before applying
the intersection theorem to the quotient. -/
private theorem intersection {D E : Type*} [CommRing D] [CommRing E]
    (p : D →+* E) (hp : Function.Surjective p) {n : ℕ} (g : Fin n → E)
    (hg : Koszul.IsH1Regular g) :
    let J := Ideal.comap p (Ideal.span (Set.range g))
    RingHom.ker p ⊓ J ^ 2 = RingHom.ker p * J := by
  intro J
  let e := (p.quotientKerEquivOfSurjective hp).symm
  have he : e.toRingHom.comp p = Ideal.Quotient.mk (RingHom.ker p) := by
    ext x
    apply e.symm.injective
    change e.symm (e (p x)) = _
    rw [RingEquiv.symm_apply_apply]
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk hp x).symm
  have hle : RingHom.ker p ≤ J := by
    intro x hx
    unfold J
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact Submodule.zero_mem _
  refine Koszul.inf_sq_eq_mul_of_quotient_generated_by_isH1Regular _ _ hle _
    ?_ (isH1Regular_map_ringEquiv e g hg)
  rw [← he, ← Ideal.map_map, show Ideal.map p J = _ from
    Ideal.map_comap_of_surjective p hp (Ideal.span (Set.range g)), Ideal.map_span,
    ← Set.range_comp]; rfl

private theorem flat_polynomial_inclusion (R : Type*) [CommRing R] (ι σ : Type*) :
    let _ := (MvPolynomial.rename (R := R) (Sum.inr : σ → ι ⊕ σ)).toAlgebra
    Module.Flat (MvPolynomial σ R) (MvPolynomial (ι ⊕ σ) R) := by
  intro alg
  let e : MvPolynomial (ι ⊕ σ) R ≃ₐ[MvPolynomial σ R] MvPolynomial ι (MvPolynomial σ R) :=
    AlgEquiv.ofCommutes (MvPolynomial.sumAlgEquiv R ι σ).toRingEquiv fun p =>
      DFunLike.congr_fun
        (MvPolynomial.sumAlgEquiv_comp_rename_inr R ι σ) p
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- Compare the canonical homology map to the conormal map in any chosen
presentation of the target. A factorization in this direction suffices. -/
private theorem homology_injective [Module.Flat S T] {ι : Type*} (Q : Generators R T ι)
    (f : (Generators.self R S).toExtension.Hom Q.toExtension)
    (hinj : Function.Injective ((Extension.Cotangent.map f).liftBaseChange T)) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  let P := (Generators.self R S).toExtension
  let b := (Generators.defaultHom (Generators.self R T) Q).toExtensionHom
  let g := (Algebra.H1Cotangent.map R R S T).liftBaseChange T
  have fac : (Extension.H1Cotangent.map b).restrictScalars S ∘ₗ Algebra.H1Cotangent.map R R S T =
      Extension.H1Cotangent.map f := by
    rw [Algebra.H1Cotangent.map, ← Extension.H1Cotangent.map_comp]
    exact Extension.H1Cotangent.map_eq _ _
  have comm : (Extension.Cotangent.map f).liftBaseChange T ∘ₗ P.h1Cotangentι.baseChange T =
      Q.toExtension.h1Cotangentι ∘ₗ Extension.H1Cotangent.map b ∘ₗ g := by
    refine AlgebraTensorModule.ext fun t x => ?_
    simp only [g, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
      map_smul]
    exact congrArg (fun y => t • Q.toExtension.h1Cotangentι y) (DFunLike.congr_fun fac x).symm
  have inj : Function.Injective (P.h1Cotangentι.baseChange T) :=
    Module.Flat.lTensor_preserves_injective_linearMap P.h1Cotangentι
      Extension.h1Cotangentι_injective
  intro x y hxy
  change g x = g y at hxy
  apply inj
  apply hinj
  change ((Extension.Cotangent.map f).liftBaseChange T ∘ₗ P.h1Cotangentι.baseChange T) x =
    ((Extension.Cotangent.map f).liftBaseChange T ∘ₗ P.h1Cotangentι.baseChange T) y
  rw [comm]
  exact congrArg (fun z => Q.toExtension.h1Cotangentι (Extension.H1Cotangent.map b z)) hxy

private theorem of_presentation [Module.Flat S T] {ι : Type w'} (x : ι → T)
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (f : Fin n → MvPolynomial ι S)
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T).toRingHom =
      Ideal.span (Set.range f))
    (hreg : Koszul.IsH1Regular f) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  let P := Generators.self R S
  let Q : Generators S T ι := Generators.ofSurjective x hx
  let m := (Q.toComp P).toExtensionHom
  let p : (Q.comp P).Ring →+* Q.Ring := (Q.ofComp P).toAlgHom
  have h : Q.ker = Ideal.span (Set.range f) := by
    rw [Generators.ker_eq_ker_aeval_val]
    exact hf
  have kernel : (Q.comp P).ker = (Ideal.span (Set.range f)).comap p := by
    rw [← h]
    ext z
    rw [Ideal.mem_comap]
    change MvPolynomial.aeval (Q.comp P).val z = 0 ↔
      MvPolynomial.aeval Q.val ((Q.ofComp P).toAlgHom z) = 0
    rw [Generators.Hom.algebraMap_toAlgHom, Algebra.algebraMap_self_apply]
  apply homology_injective (Q.comp P) m
  let _ : Algebra P.toExtension.Ring (Q.comp P).toExtension.Ring := m.toRingHom.toAlgebra
  have : Module.Flat P.toExtension.Ring (Q.comp P).toExtension.Ring := by
    change @Module.Flat _ _ _ _ (Q.toComp P).toAlgHom.toAlgebra.toModule
    rw [Generators.toComp_toAlgHom]
    exact flat_polynomial_inclusion R ι S
  apply conormal_injective _ _ m rfl
  have hm : P.toExtension.ker.map m.toRingHom = RingHom.ker p :=
    Generators.map_toComp_ker Q P
  rw [hm]
  change RingHom.ker p ⊓ (Q.comp P).ker ^ 2 = RingHom.ker p * (Q.comp P).ker
  rw [kernel]
  exact intersection p (Generators.toAlgHom_ofComp_surjective Q P) f hreg

/-- A kernel element vanishes on any chart where the map is injective.
The tensor cancellation isomorphism identifies the source on the chart. -/
private theorem vanish_on_chart (U : Type*) [CommRing U] [Algebra R U] [Algebra S U]
    [Algebra T U] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
    (h : Function.Injective ((Algebra.H1Cotangent.map R R S U).liftBaseChange U))
    (z : T ⊗[S] Algebra.H1Cotangent R S)
    (hz : (Algebra.H1Cotangent.map R R S T).liftBaseChange T z = 0) :
    (1 : U) ⊗ₜ[T] z = 0 := by
  let e := AlgebraTensorModule.cancelBaseChange S T U U (Algebra.H1Cotangent R S)
  let r := Algebra.H1Cotangent.map R R T U
  let k := (Algebra.H1Cotangent.map R R S U).liftBaseChange U
  have comp : r.restrictScalars S ∘ₗ Algebra.H1Cotangent.map R R S T =
      Algebra.H1Cotangent.map R R S U := by
    unfold r Algebra.H1Cotangent.map
    rw [← Extension.H1Cotangent.map_comp]
    exact Extension.H1Cotangent.map_eq _ _
  have eq : k.restrictScalars T ∘ₗ e.toLinearMap.restrictScalars T ∘ₗ
      _root_.TensorProduct.mk T U (T ⊗[S] Algebra.H1Cotangent R S) 1 =
      r ∘ₗ (Algebra.H1Cotangent.map R R S T).liftBaseChange T := by
    refine AlgebraTensorModule.ext fun t x => ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, _root_.TensorProduct.mk_apply,
      LinearEquiv.coe_toLinearMap, e, AlgebraTensorModule.cancelBaseChange_tmul, k,
      LinearMap.liftBaseChange_tmul, map_smul, Algebra.smul_def t (1 : U), mul_one,
      IsScalarTower.algebraMap_smul]
    exact congrArg (t • ·) (DFunLike.congr_fun comp x).symm
  apply e.injective
  apply h
  change k (e ((1 : U) ⊗ₜ[T] z)) = k (e 0)
  exact (DFunLike.congr_fun eq z).trans (by rw [LinearMap.comp_apply, hz, map_zero,
    map_zero, map_zero])

end

end Algebra.CotangentRelations

namespace Algebra

open CotangentRelations

theorem injective_liftBaseChange_h1CotangentMap_of_ker_eq_span_range_of_forall_exists_alternating
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    {ι : Type w'} (x : ι → T)
    (hx : Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T))
    {n : ℕ} (f : Fin n → MvPolynomial ι S)
    (hf : RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] T).toRingHom =
      Ideal.span (Set.range f))
    (hsyz : ∀ c : Fin n → MvPolynomial ι S, ∑ j, c j * f j = 0 →
      ∃ d : Fin n → Fin n → MvPolynomial ι S,
        (∀ j, d j j = 0) ∧ (∀ j l, d j l = -d l j) ∧ ∀ j, c j = ∑ l, f l * d j l) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  exact of_presentation x hx f hf (regular_of_alternating f hsyz)

theorem injective_liftBaseChange_h1CotangentMap_of_span_eq_top_of_forall_exists_isWeaklyRegular
    {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat S T]
    (s : Set T) (hs : Ideal.span s = ⊤)
    (H : ∀ g ∈ s, ∃ (ι : Type w') (x : ι → Localization.Away g) (f : List (MvPolynomial ι S)),
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g) ∧
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial ι S →ₐ[S] Localization.Away g).toRingHom =
        Ideal.ofList f ∧
      ∀ (m : Ideal (MvPolynomial ι S)) [m.IsMaximal], Ideal.ofList f ≤ m →
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m)
          (f.map (algebraMap (MvPolynomial ι S) (Localization.AtPrime m)))) :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  change z ∈ (⊥ : Submodule T (T ⊗[S] Algebra.H1Cotangent R S))
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hs _ ?_
  rintro ⟨g, hg⟩
  obtain ⟨ι, x, f, hx, hf, hreg⟩ := H g hg
  have : Module.Flat S (Localization.Away g) := Module.Flat.trans S T (Localization.Away g)
  have h := vanish_on_chart (Localization.Away g)
    (of_presentation x hx f.get (hf.trans (span_get f)) (regular_of_local_sequence f hreg)) z hz
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
    (f := _root_.TensorProduct.mk T (Localization.Away g) _ 1) (m := z)).mp h
  exact ⟨n, hn⟩

end Algebra

/-- Smooth maps are syntomic. Use the Stacks local complete intersection
criterion for injectivity on the first homology of the naive cotangent complex. -/
theorem Algebra.H1Cotangent.liftBaseChange_map_injective_of_smooth
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra.Smooth S T] :
    Function.Injective ((Algebra.H1Cotangent.map R R S T).liftBaseChange T) := by
  let P := Algebra.Generators.self R S
  let Q := Algebra.Generators.self R T
  let h : P.toExtension.Hom Q.toExtension := (Algebra.Generators.defaultHom P Q).toExtensionHom
  let ψ := NaiveCotangent.nlExtensionBaseChangeMap (T := T) h
  let b := NaiveCotangent.h1BaseChangeMap T P
  have hlci : RingHom.IsLocalCompleteIntersection (algebraMap S T) := by
    refine ((RingHom.syntomic_iff_flat_and_isLocalCompleteIntersection (algebraMap S T)).mp ?_).2
    rw [toAlgebra_algebraMap]
    exact Algebra.Smooth.syntomic S T
  have hψ : Function.Injective ψ.onH₁ :=
    NaiveCotangent.injective_onH₁_nlExtensionBaseChangeMap_of_isLocalCompleteIntersection hlci h
  have hb : Function.Injective b := by
    intro x y hxy
    apply Module.Flat.lTensor_preserves_injective_linearMap
      (M := T) (LinearMap.ker P.toExtension.cotangentComplex).subtype
      (LinearMap.ker P.toExtension.cotangentComplex).injective_subtype
    exact congrArg Subtype.val hxy
  have hcomp :
      (Algebra.H1Cotangent.map R R S T).liftBaseChange T = ψ.onH₁.comp b := by
    refine TensorProduct.AlgebraTensorModule.ext fun t x => ?_
    apply Algebra.Extension.h1Cotangentι_injective (P := Q.toExtension)
    change (((Algebra.H1Cotangent.map R R S T).liftBaseChange T) (t ⊗ₜ[S] x)).val =
      (Algebra.Extension.Cotangent.map h).liftBaseChange T
        ((LinearMap.ker P.toExtension.cotangentComplex).subtype.baseChange T (t ⊗ₜ[S] x))
    rfl
  rw [hcomp]
  exact hψ.comp hb

theorem Algebra.H1Cotangent.liftBaseChange_map_injective_of_etale (R D T : Type u)
    [CommRing R] [CommRing D] [CommRing T] [Algebra R D] [Algebra D T] [Algebra R T]
    [IsScalarTower R D T]
    [Algebra.Etale D T] :
    Function.Injective ((Algebra.H1Cotangent.map R R D T).liftBaseChange T) :=
  Algebra.H1Cotangent.liftBaseChange_map_injective_of_smooth R D T
