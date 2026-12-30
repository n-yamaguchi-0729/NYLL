/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Nyll.SchemeTheory.RingTheory.Dilatation.Basic
public import Nyll.SchemeTheory.RingTheory.Dilatation.UniversalProperty
public import Nyll.SchemeTheory.RingTheory.Smooth.Charts

/-!
# Polynomial charts and differentials of affine dilatations

The universal lift along the substitution sending the transverse variables
to their multiples gives the inverse to evaluation at divided coordinates.
The Stacks tensor comparison then transports this model to étale charts.
-/

@[expose] public section

namespace AffineDilatation

open MvPolynomial

universe u v

/-- A change of coefficients with principal image lifts through the chart. -/
theorem exists_lift_of_dvd
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (I : Ideal A) (a : A) (f : A →ₐ[R] B)
    (reg : IsSMulRegular B (f a)) (div : ∀ x ∈ I, f a ∣ f x) :
    ∃ φ : Ring I a →ₐ[R] B, ∀ x, φ (algebraMap A (Ring I a) x) = f x := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have h : IsSMulRegular B a := by
    intro x y eq
    apply reg
    change f a * x = f a * y
    exact eq
  have images : I.map (algebraMap A B) ≤ Ideal.span {algebraMap A B a} := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun x hx => Ideal.mem_span_singleton.mpr (div x hx)
  obtain ⟨φ⟩ := (nonempty_algHom_and_subsingleton_of_isSMulRegular I a h images).1
  exact ⟨φ.restrictScalars R, fun x => φ.commutes x⟩

theorem nonempty_algEquiv_mvPolynomial_sum
    {R : Type u} [CommRing R] (π : R) (hπ : IsSMulRegular R π) (σ : Type v) (τ : Type v) :
    ∃ e : AffineDilatation.Ring
          (Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : τ => (MvPolynomial.X
            (Sum.inr j) : MvPolynomial (σ ⊕ τ) R))))
          (MvPolynomial.C π) ≃ₐ[R] MvPolynomial (σ ⊕ τ) R,
      (∀ i : σ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inl i))) =
        MvPolynomial.X (Sum.inl i)) ∧
      (∀ j : τ, e (AffineDilatation.divElem _ (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))) = MvPolynomial.X (Sum.inr j)) ∧
      (∀ j : τ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inr j))) =
          MvPolynomial.C π * MvPolynomial.X (Sum.inr j)) := by
  let P := MvPolynomial (σ ⊕ τ) R
  let t : P := C π
  let z (j : τ) : P := X (Sum.inr j)
  let I : Ideal P := Ideal.span (insert t (Set.range z))
  let B := Ring I t
  let scale : P →ₐ[R] P := aeval (Sum.elim (fun i => X (Sum.inl i)) (fun j => t * z j))
  have ht : scale t = t := aeval_C _ _
  have left (i : σ) : scale (X (Sum.inl i)) = X (Sum.inl i) := aeval_X _ _
  have right (j : τ) : scale (z j) = t * z j := aeval_X _ _
  have reg : IsSMulRegular P (scale t) := by
    rw [ht]
    exact IsSMulRegular.of_flat (S := P) hπ
  have div : ∀ x ∈ I, scale t ∣ scale x := by
    have h : I ≤ Ideal.comap scale (Ideal.span {scale t}) := by
      apply Ideal.span_le.mpr
      rintro x (rfl | ⟨j, rfl⟩)
      · exact Ideal.mem_span_singleton_self _
      · erw [Ideal.mem_comap, ht, right]
        exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    exact fun x hx => Ideal.mem_span_singleton.mp (h hx)
  obtain ⟨φ, base⟩ := exists_lift_of_dvd I t scale reg div
  let j := IsScalarTower.toAlgHom R P B
  have inI (k : τ) : z k ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  let w (k : τ) := divElem I t (z k) (inI k)
  have φw (k : τ) : φ (w k) = z k := by
    apply reg
    change scale t * φ (w k) = scale t * z k
    calc
      _ = φ (algebraMap P B t * w k) := by rw [map_mul, base]
      _ = scale (z k) := by rw [show algebraMap P B t * w k = algebraMap P B (z k) from
        algebraMap_mul_divElem I t (z k) (inI k), base]
      _ = _ := by rw [right, ht]
  let ψ : P →ₐ[R] B := aeval (Sum.elim (fun i => j (X (Sum.inl i))) w)
  have ψleft (i : σ) : ψ (X (Sum.inl i)) = algebraMap P B (X (Sum.inl i)) := aeval_X _ _
  have ψright (k : τ) : ψ (z k) = w k := aeval_X _ _
  have ψt : ψ t = algebraMap P B t :=
    (ψ.commutes π).trans (IsScalarTower.algebraMap_apply R P B π)
  have split : ψ.comp scale = j := by
    apply MvPolynomial.algHom_ext
    rintro (i | k)
    · exact (congrArg ψ (left i)).trans (ψleft i)
    · change ψ (scale (z k)) = algebraMap P B (z k)
      rw [right, map_mul, ψt, ψright]
      exact algebraMap_mul_divElem I t (z k) (inI k)
  have inverse : φ.comp ψ = AlgHom.id R P := by
    apply MvPolynomial.algHom_ext
    rintro (i | k)
    · rw [AlgHom.comp_apply, ψleft, base, left, AlgHom.id_apply]
    · exact (congrArg φ (ψright k)).trans (φw k)
  have retract : ψ.comp φ = AlgHom.id R B := by
    let h := ψ.comp φ
    have fixed (x : P) : h (algebraMap P B x) = algebraMap P B x := by
      change ψ (φ (algebraMap P B x)) = _
      rw [base]
      exact DFunLike.congr_fun split x
    apply AlgHom.ext
    intro x
    obtain ⟨n, r, _, eq⟩ := exists_numerator I t x
    rw [Algebra.smul_def] at eq
    have regular := (isSMulRegular_and_map_eq_span_singleton I t
      (Ideal.subset_span (Set.mem_insert _ _))).1
    apply IsSMulRegular.pow n regular
    change t ^ n • h x = t ^ n • x
    rw [Algebra.smul_def, Algebra.smul_def, eq, ← fixed (t ^ n), ← map_mul, eq, fixed]
  exact ⟨AlgEquiv.ofAlgHom φ ψ inverse retract,
    fun i => (base _).trans (left i), φw, fun k => (base _).trans (right k)⟩

end AffineDilatation

section

namespace SchemeTheory.DilatationBaseChange.Tensor


open TensorProduct

universe u

private theorem subalgebra_eq_blowup0BIP
    {P : Type*} [CommRing P] (I : Ideal P) (a : P) (ha : a ∈ I) :
    AffineDilatation.subalgebra I a = affineBlowup0BIP I a ha := by
  ext x
  rw [AffineDilatation.mem_subalgebra_iff_exists_mem_pow I a ha, mem_affineBlowup_iff0BIP]
  constructor
  · rintro ⟨n, g, hg, hx⟩
    exact ⟨n, g, hg, hx.symm⟩
  · rintro ⟨n, g, hg, hx⟩
    exact ⟨n, g, hg, hx.symm⟩

private theorem blowup0BIP_equiv_divElem
    {P : Type*} [CommRing P] (I : Ideal P) (a : P) (ha : a ∈ I) (g : P) (hg : g ∈ I) :
    Subalgebra.equivOfEq _ _ (subalgebra_eq_blowup0BIP I a ha) (AffineDilatation.divElem I a g hg) =
      (⟨frac a g 1, ⟨1, g, by simpa only [pow_one] using hg, rfl⟩⟩ :
        affineBlowup0BIP I a ha) := by
  apply Subtype.ext
  change IsLocalization.mk' (Localization.Away a) g _ = frac a g 1
  unfold frac
  congr 1
  exact Subtype.ext (pow_one a).symm

theorem _root_.AffineDilatation.nonempty_algEquiv_tensorProduct_of_flat_of_map_eq
    {P : Type u} [CommRing P] (I : Ideal P) (a : P) (ha : a ∈ I)
    {C : Type u} [CommRing C] [Algebra P C] [Module.Flat P C]
    (J : Ideal C) (b : C) (hJ : I.map (algebraMap P C) = J) (hb : algebraMap P C a = b) :
    ∃ e : C ⊗[P] AffineDilatation.Ring I a ≃ₐ[C] AffineDilatation.Ring J b,
      ∀ (g : P) (hg : g ∈ I),
        e (1 ⊗ₜ AffineDilatation.divElem I a g hg) =
          AffineDilatation.divElem J b (algebraMap P C g) (hJ ▸ Ideal.mem_map_of_mem (algebraMap
            P C) hg) := by
  subst J
  subst b
  let B := affineBlowup0BIP I a ha
  let T := C ⊗[P] B
  let aC := algebraMap P C a
  let IC := I.map (algebraMap P C)
  have haC : aC ∈ IC := Ideal.mem_map_of_mem _ ha
  let eP := Subalgebra.equivOfEq _ _ (subalgebra_eq_blowup0BIP I a ha)
  let eC := Subalgebra.equivOfEq _ _ (subalgebra_eq_blowup0BIP IC aC haC)
  have hregB : IsSMulRegular B a := by
    change IsSMulRegular (affineBlowup0BIP I a ha) a
    rw [← subalgebra_eq_blowup0BIP I a ha]
    exact (AffineDilatation.isSMulRegular_and_map_eq_span_singleton I a ha).1
  have hregT : IsSMulRegular T aC :=
    hregB.of_flat_of_isBaseChange (TensorProduct.isBaseChange P B C)
  obtain ⟨Φ, hΦ, hsurj, hker⟩ := affineBlowup_baseChange (S := C) I a ha
  have hinj : Function.Injective Φ := by
    apply (RingHom.injective_iff_ker_eq_bot Φ.toRingHom).2
    rw [hker]
    apply le_antisymm _ bot_le
    rintro t ⟨n, hn⟩
    change t = (0 : T)
    apply IsSMulRegular.pow n hregT
    change aC ^ n • (t : T) = aC ^ n • (0 : T)
    calc
      aC ^ n • (t : T) = algebraMap C T (aC ^ n) * t :=
        Algebra.smul_def (R := C) (A := T) (aC ^ n) t
      _ = 0 := by rw [map_pow]; exact hn
      _ = aC ^ n • (0 : T) := (smul_zero _).symm
  let eΦ := AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let eT := Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) eP
  refine ⟨(eT.trans eΦ).trans eC.symm, fun g hg ↦ ?_⟩
  change eC.symm (Φ (eT (1 ⊗ₜ[P] AffineDilatation.divElem I a g hg))) =
    AffineDilatation.divElem IC aC (algebraMap P C g) _
  apply eC.injective
  rw [eC.apply_symm_apply]
  simp only [eT, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change Φ (1 ⊗ₜ[P] eP (AffineDilatation.divElem I a g hg)) =
    eC (AffineDilatation.divElem IC aC (algebraMap P C g) _)
  simp only [eP, eC, blowup0BIP_equiv_divElem]
  simpa only [map_one, one_mul] using hΦ (1 : C) 1 g (by simpa only [pow_one] using hg)

end SchemeTheory.DilatationBaseChange.Tensor
end

namespace SchemeTheory.DilatationBaseChange.Kaehler

open TensorProduct KaehlerDifferential

universe u v

namespace KaehlerBasis

theorem exists_algebra_formallyEtale
    {P P' C C' : Type u} [CommRing P] [CommRing P'] [CommRing C] [CommRing C']
    [Algebra P P'] [Algebra P C] [Algebra C C'] [Algebra P C'] [IsScalarTower P C C']
      [Algebra.FormallyEtale P C]
    (e : C ⊗[P] P' ≃ₐ[C] C') :
    ∃ _ : Algebra P' C', IsScalarTower P P' C' ∧ Algebra.FormallyEtale P' C' ∧
      ∀ p' : P', algebraMap P' C' p' = e ((1 : C) ⊗ₜ p') := by
  let incl : P' →ₐ[P] C' :=
    (e.restrictScalars P).toAlgHom.comp Algebra.TensorProduct.includeRight
  let alg : Algebra P' C' := incl.toRingHom.toAlgebra
  have tower : IsScalarTower P P' C' :=
    IsScalarTower.of_algebraMap_eq fun x => (incl.commutes x).symm
  have formula (x : P') : algebraMap P' C' x = e (1 ⊗ₜ[P] x) := rfl
  let swap := Algebra.TensorProduct.comm P P' C
  let iso : P' ⊗[P] C ≃ₐ[P'] C' := AlgEquiv.ofCommutes
    (e := (swap.trans (e.restrictScalars P)).toRingEquiv) fun x => by
      change e (swap (x ⊗ₜ[P] (1 : C))) = algebraMap P' C' x
      unfold swap
      rw [Algebra.TensorProduct.comm_tmul, formula]
  exact ⟨alg, tower, Algebra.FormallyEtale.of_equiv iso, formula⟩

theorem smul_D_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (r : R) (t : A) :
    algebraMap R A r • D R A t = D R A (algebraMap R A r * t) := by
  rw [← Algebra.smul_def, Derivation.map_smul, algebraMap_smul]

theorem exists_basis_of_formallyEtale
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra
      S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    {ι : Type v} (s : ι → S) (bS : Module.Basis ι S Ω[S⁄R]) (hbS : ∀ k, bS k = D R S (s k)) :
    ∃ bT : Module.Basis ι T Ω[T⁄R], ∀ k, bT k = D R T (algebraMap S T (s k)) := by
  refine ⟨(Algebra.TensorProduct.basis T bS).map
    (tensorKaehlerEquivOfFormallyEtale R S T), fun k => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hbS,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]

theorem exists_basis_of_algEquiv
    {R A Q : Type u} [CommRing R] [CommRing A] [CommRing Q] [Algebra R A] [Algebra R Q]
    (e : A ≃ₐ[R] Q) {ι : Type v} (q : ι → Q) (b : Module.Basis ι Q Ω[Q⁄R]) (hb : ∀ k, b k = D R
      Q (q k)) :
    ∃ b' : Module.Basis ι A Ω[A⁄R], ∀ k, b' k = D R A (e.symm (q k)) := by
  let : Algebra Q A := e.symm.toRingHom.toAlgebra
  have : IsScalarTower R Q A := IsScalarTower.of_algebraMap_eq fun r => (e.symm.commutes r).symm
  have : Algebra.FormallyEtale Q Q :=
    Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  have : Algebra.FormallyEtale Q A := Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofCommutes (e := e.symm.toRingEquiv) (R := Q) fun _ => rfl)
  obtain ⟨basis, eq⟩ := exists_basis_of_formallyEtale (T := A) q b hb
  exact ⟨basis, eq⟩

theorem exists_basis_assemble
    {R P P' C C' Q : Type u} [CommRing R] [CommRing P] [CommRing P'] [CommRing C] [CommRing C']
      [CommRing Q]
    [Algebra R P] [Algebra R C] [Algebra P C] [IsScalarTower R P C]
    [Algebra P P'] [Algebra R P'] [IsScalarTower R P P']
    [Algebra C C'] [Algebra P C'] [Algebra R C'] [IsScalarTower P C C'] [IsScalarTower R C C']
    [Algebra R Q] [Algebra.FormallyEtale P C]
    (e₂ : C ⊗[P] P' ≃ₐ[C] C') (e₃ : P' ≃ₐ[R] Q)
    {ι : Type v} (q : ι → Q) (bQ : Module.Basis ι Q Ω[Q⁄R]) (hbQ : ∀ k, bQ k = D R Q (q k)) :
    ∃ bC' : Module.Basis ι C' Ω[C'⁄R], ∀ k, bC' k = D R C' (e₂ ((1 : C) ⊗ₜ e₃.symm (q k))) := by
  obtain ⟨structureMap, tower, etale, incl⟩ := exists_algebra_formallyEtale e₂
  have : IsScalarTower R P C' := IsScalarTower.to₁₂₄ R P C C'
  have : IsScalarTower R P' C' := IsScalarTower.to₁₃₄ R P P' C'
  obtain ⟨b, db⟩ := exists_basis_of_algEquiv e₃ q bQ hbQ
  obtain ⟨extended, dext⟩ := exists_basis_of_formallyEtale (T := C') (e₃.symm ∘ q) b db
  exact ⟨extended, fun k => (dext k).trans (congrArg (D R C') (incl _))⟩

end KaehlerBasis

theorem _root_.AffineDilatation.exists_basis_kaehlerDifferential_of_smooth_of_basis
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]
    {r n : ℕ} (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hby : ∀ i, b (Sum.inl i) = D R C (y i)) (hbz : ∀ j, b (Sum.inr j) = D R C (z j)) :
    ∃ b' : Module.Basis (Fin r ⊕ Fin n)
        (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π))
        Ω[AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π)⁄R],
      (∀ i, b' (Sum.inl i) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π))
          (algebraMap C _ (y i))) ∧
      (∀ j, (algebraMap R
          (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
            (algebraMap R C π)) π) •
          b' (Sum.inr j) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π))
          (algebraMap C _ (z j))) := by
  let P := MvPolynomial (Fin r ⊕ Fin n) R
  let coordinates := Sum.elim y z
  let ev : P →ₐ[R] C := MvPolynomial.aeval coordinates
  let : Algebra P C := ev.toRingHom.toAlgebra
  have : IsScalarTower R P C := IsScalarTower.of_algebraMap_eq fun t => (ev.commutes t).symm
  have eval (i : Fin r ⊕ Fin n) : algebraMap P C (MvPolynomial.X i) = coordinates i :=
    MvPolynomial.aeval_X _ _
  have : Algebra.Etale P C := Algebra.Etale.of_basis_eq_D coordinates b
    (by
      rintro (i | j)
      · exact hby i
      · exact hbz j) eval
  let t : P := MvPolynomial.C π
  let vars (j : Fin n) : P := MvPolynomial.X (Sum.inr j)
  let I := Ideal.span (insert t (Set.range vars))
  let J := Ideal.span (insert (algebraMap R C π) (Set.range z))
  let S := AffineDilatation.Ring I t
  let T := AffineDilatation.Ring J (algebraMap R C π)
  have parameter : algebraMap P C t = algebraMap R C π := ev.commutes π
  have centre : I.map (algebraMap P C) = J := by
    have eq : algebraMap P C ∘ vars = z := funext fun j => eval (Sum.inr j)
    unfold I J
    rw [Ideal.map_span, Set.image_insert_eq, parameter, ← Set.range_comp, eq]
  obtain ⟨comparison, fractions⟩ :=
    AffineDilatation.nonempty_algEquiv_tensorProduct_of_flat_of_map_eq
    I t (Ideal.subset_span (Set.mem_insert _ _)) J _ centre parameter
  have prime : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hπ
  obtain ⟨model, left, right, _⟩ := AffineDilatation.nonempty_algEquiv_mvPolynomial_sum π
    (IsSMulRegular.of_ne_zero prime.ne_zero) (Fin r) (Fin n)
  obtain ⟨basis, db⟩ := KaehlerBasis.exists_basis_assemble (R := R) (P' := S) (C' := T)
    comparison model MvPolynomial.X (mvPolynomialBasis R _) (mvPolynomialBasis_apply R _)
  let incl : S →ₐ[P] T :=
    (comparison.restrictScalars P).toAlgHom.comp Algebra.TensorProduct.includeRight
  have basis_eq (k) : basis k = D R T (incl (model.symm (MvPolynomial.X k))) := db k
  refine ⟨basis, fun i => ?_, fun j => ?_⟩
  · have h := (AlgEquiv.symm_apply_eq model).mpr (left i).symm
    rw [basis_eq, h, incl.commutes, IsScalarTower.algebraMap_apply P C T]
    exact congrArg (fun c => D R T (algebraMap C T c)) (eval (Sum.inl i))
  · have h := (AlgEquiv.symm_apply_eq model).mpr (right j).symm
    have mem : vars j ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    have eq : incl (AffineDilatation.divElem I t (vars j) mem) =
        AffineDilatation.divElem J (algebraMap R C π) (algebraMap P C (vars j))
          (centre ▸ Ideal.mem_map_of_mem (algebraMap P C) mem) := fractions _ mem
    rw [basis_eq, h, eq, KaehlerBasis.smul_D_eq, IsScalarTower.algebraMap_apply R C T,
      AffineDilatation.algebraMap_mul_divElem]
    exact congrArg (fun c => D R T (algebraMap C T c)) (eval (Sum.inr j))

end SchemeTheory.DilatationBaseChange.Kaehler
