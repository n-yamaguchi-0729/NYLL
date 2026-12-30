/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.AlgEquivCompEqKerEq
public import Mathlib.RingTheory.Flat.Basic

/-! # Comparing two presentations after extending constants -/

@[expose] public section

open scoped TensorProduct

namespace AlgebraicCurve.SemilinearAut

universe v

/-- Scalar extension of a map between presented fields. Flatness over the original
constants lets us compare the two multiplication maps on the smaller tensor product. -/
theorem extendConstantEmbedding
    {K F C L N M : Type*} [Field K] [Field F] [Field C] [Field L] [Field N] [Field M]
    [IsAlgClosed K] [Algebra K F] [Algebra K C] [Algebra K L] [Algebra C L]
    [Algebra F L] [IsScalarTower K C L] [IsScalarTower K F L]
    [Algebra K N] [Algebra K M] [Algebra C M] [Algebra N M]
    [IsScalarTower K C M] [IsScalarTower K N M]
    (finite : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (tr : ∃ z : L, Transcendental C z)
    (gen : IntermediateField.adjoin C (Set.range (algebraMap F L)) = ⊤)
    (finite' : ∃ x : N, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set N)) N)
    (tr' : ∃ z : M, Transcendental C z)
    (gen' : IntermediateField.adjoin C (Set.range (algebraMap N M)) = ⊤)
    (i : F →ₐ[K] N) :
    ∃ φ : L →ₐ[C] M, ∀ b, φ (algebraMap F L b) = algebraMap N M (i b) := by
  let α : C ⊗[K] F →ₐ[C] L := Algebra.TensorProduct.lift (Algebra.ofId C L)
    (IsScalarTower.toAlgHom K F L) (fun _ _ => Commute.all _ _)
  let γ : C ⊗[K] N →ₐ[C] M := Algebra.TensorProduct.lift (Algebra.ofId C M)
    (IsScalarTower.toAlgHom K N M) (fun _ _ => Commute.all _ _)
  let base : C ⊗[K] F →ₐ[C] C ⊗[K] N := Algebra.TensorProduct.map (AlgHom.id C C) i
  have mono : Function.Injective base :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id : C →ₗ[K] C) i.toLinearMap
      (fun _ _ h => h) i.injective
  let β := γ.comp base
  have equal : RingHom.ker α.toRingHom = RingHom.ker β.toRingHom :=
    ((RingHom.injective_iff_ker_eq_bot α.toRingHom).mp
      (constantExtensionMulMap_injective finite tr gen)).trans
      ((RingHom.injective_iff_ker_eq_bot β.toRingHom).mp
        ((constantExtensionMulMap_injective finite' tr' gen').comp mono)).symm
  have right (b : F) : α ((1 : C) ⊗ₜ[K] b) = algebraMap F L b := by
    change algebraMap C L 1 * algebraMap F L b = _
    rw [map_one, one_mul]
  have dense : Subfield.closure (Set.range α) = ⊤ := by
    apply top_unique
    have full : Subfield.closure (Set.range (algebraMap C L) ∪ Set.range (algebraMap F L))
        = ⊤ := by
      simpa only [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] using
        congrArg IntermediateField.toSubfield gen
    rw [← full]
    apply Subfield.closure_mono
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨algebraMap C (C ⊗[K] F) a, α.commutes a⟩
    · exact ⟨_, right b⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_comp_eq_of_ker_eq_of_closure_range_eq_top α β equal dense
  refine ⟨φ, fun b => ?_⟩
  rw [← right]
  refine (DFunLike.congr_fun hφ ((1 : C) ⊗ₜ[K] b)).trans ?_
  change γ (base ((1 : C) ⊗ₜ[K] b)) = _
  rw [show base ((1 : C) ⊗ₜ[K] b) = (1 : C) ⊗ₜ[K] i b from
    Algebra.TensorProduct.map_tmul (AlgHom.id C C) i (1 : C) b]
  change algebraMap C M 1 * algebraMap N M (i b) = _
  rw [map_one, one_mul]

/-- The two tensor presentations have zero kernel. The resulting map is onto
because it hits all generators of the target. Keeping the two algebra structures
separate lets us apply this even when the underlying fields coincide. -/
private theorem comparePresentations
    {K F C : Type*} {L : Type v} [Field K] [Field F] [Field C] [Field L]
    [IsAlgClosed K] [Algebra K F] [Algebra K C] [Algebra K L] [Algebra C L]
    [Algebra F L] [IsScalarTower K C L] [IsScalarTower K F L]
    (finite : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (tr : ∃ z : L, Transcendental C z)
    (gen : IntermediateField.adjoin C (Set.range (algebraMap F L)) = ⊤)
    (M : Type v) [Field M] [Algebra K M] [Algebra C M] [Algebra F M]
    [IsScalarTower K C M] [IsScalarTower K F M]
    (tr' : ∃ z : M, Transcendental C z)
    (gen' : IntermediateField.adjoin C (Set.range (algebraMap F M)) = ⊤) :
    ∃ φ : L ≃+* M, (∀ a, φ (algebraMap C L a) = algebraMap C M a) ∧
      ∀ b, φ (algebraMap F L b) = algebraMap F M b := by
  obtain ⟨φ, source⟩ :=
    extendConstantEmbedding finite tr gen finite tr' gen' (AlgHom.id K F)
  have onto : Function.Surjective φ := by
    apply AlgHom.fieldRange_eq_top.mp
    apply top_unique
    rw [← gen']
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨b, rfl⟩
    exact ⟨_, source b⟩
  exact ⟨RingEquiv.ofBijective φ.toRingHom ⟨φ.injective, onto⟩, φ.commutes, source⟩

theorem existsUnique_baseAut_eq_smul_algebraMap_eq_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (g : SemilinearAut K F) (τ : K' ≃+* K')
    (hτ : ∀ a : K, τ (algebraMap K K' a) = algebraMap K K' (SemilinearAut.baseAut g a)) :
    ∃! g' : SemilinearAut K' F',
      (∀ c : K', SemilinearAut.baseAut g' c = τ c) ∧
      ∀ y : F, g' • algebraMap F F' y = algebraMap F F' (g • y) := by
  have presentation := comparePresentations hfg (hfg'.imp fun _ h => h.1) hgen
  let i := (algebraMap K' F').comp τ.toRingHom
  let j := (algebraMap F F').comp (toRingAut g).toRingHom
  have tower (a : K) : i (algebraMap K K' a) = j (algebraMap K F a) := by
    change algebraMap K' F' (τ (algebraMap K K' a)) =
      algebraMap F F' (toRingAut g (algebraMap K F a))
    rw [hτ, commutes, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have full : Subfield.closure (Set.range i ∪ Set.range j) = ⊤ := by
    have hi : Set.range i = Set.range (algebraMap K' F') := by
      ext z
      exact ⟨fun ⟨a, e⟩ => ⟨τ a, e⟩, fun ⟨a, e⟩ =>
        ⟨τ.symm a, (congrArg (algebraMap K' F') (τ.apply_symm_apply a)).trans e⟩⟩
    have hj : Set.range j = Set.range (algebraMap F F') := by
      ext z
      exact ⟨fun ⟨a, e⟩ => ⟨toRingAut g a, e⟩, fun ⟨a, e⟩ =>
        ⟨(toRingAut g).symm a,
          (congrArg (algebraMap F F') ((toRingAut g).apply_symm_apply a)).trans e⟩⟩
    rw [hi, hj]
    simpa only [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] using
      congrArg IntermediateField.toSubfield hgen
  have lift : ∃ φ : F' ≃+* F', (∀ a, φ (algebraMap K' F' a) = i a) ∧
      ∀ b, φ (algebraMap F F' b) = j b := by
    obtain ⟨z, hz, _⟩ := hfg'
    have tr : @Transcendental K' F' _ _ i.toAlgebra z := by
      intro alg
      exact hz (@IsAlgebraic.ringHom_of_comp_eq K' K' F' _ _ _ i.toAlgebra F' _
        inferInstance _ _ _ _ _ _ τ.toRingHom (RingHom.id F') z alg τ.injective rfl)
    let : Algebra K' F' := i.toAlgebra
    let : Algebra F F' := j.toAlgebra
    let : Algebra K F' := (i.comp (algebraMap K K')).toAlgebra
    have : IsScalarTower K K' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq tower
    apply presentation F' ⟨z, tr⟩
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.adjoin_toSubfield]
    exact full
  obtain ⟨φ, onBase, onSource⟩ := lift
  let w : SemilinearAut K' F' := ⟨(φ, τ), mem_iff.mpr onBase⟩
  refine ⟨w, ⟨fun _ => rfl, onSource⟩, ?_⟩
  rintro u ⟨base, source⟩
  apply Subtype.ext
  refine Prod.ext (RingEquiv.ext fun z => ?_) (RingEquiv.ext base)
  change toRingAut u z = φ z
  have mem : z ∈ IntermediateField.adjoin K' (Set.range (algebraMap F F')) := by
    rw [hgen]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K' (motive := fun a _ => toRingAut u a = φ a)
    ?_ ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨b, rfl⟩
    exact (source b).trans (onSource b).symm
  · intro a
    exact (commutes u a).trans ((congrArg (algebraMap K' F') (base a)).trans (onBase a).symm)
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, map_mul, ha, hb]

end AlgebraicCurve.SemilinearAut
