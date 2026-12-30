/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Completions.FiniteEtale.ClosedPrime
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.IteratedCompletion
public import Nyll.EtaleFundamentalGroups.Kummer.IteratedRadical.BaseChange

/-!
# Completion base change of an iterated radical

The iterated radical formed after completing the base is canonically the
base change of the original iterated radical.  This file fixes the induced
algebra structure in the right-factor direction and records the local,
residue, finite-etale, and chosen-closed-prime data needed by complete-local
factor consumers.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open scoped TensorProduct

universe u

/-- The canonical base-change coordinates for an iterated radical after
maximal-adic completion. -/
noncomputable def iteratedRadicalCompletionBaseChangeAlgEquiv
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    Ahat ⊗[A] B ≃ₐ[Ahat] Bhat :=
  iteratedRadicalBaseChangeAlgEquiv n a

/-- The original iterated radical acts on the completed iterated radical
through the right tensor factor of the canonical base-change equivalence.
This named definition avoids a global competing algebra instance. -/
@[reducible]
noncomputable def iteratedRadicalCompletionAlgebra
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    Algebra B Bhat := by
  dsimp only
  let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
  let B := iteratedRadical A r n a
  let Bhat := iteratedRadical Ahat r n
    (fun i ↦ algebraMap A Ahat (a i))
  let e : Ahat ⊗[A] B ≃ₐ[Ahat] Bhat :=
    iteratedRadicalCompletionBaseChangeAlgEquiv n a
  exact
    (e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] Ahat ⊗[A] B).toRingHom).toAlgebra

/-- The canonical base-change equivalence, now read as an equivalence of
algebras over the original iterated radical. -/
noncomputable def iteratedRadicalCompletionRightAlgEquiv
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let : Algebra B (Ahat ⊗[A] B) :=
      Algebra.TensorProduct.rightAlgebra
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    (Ahat ⊗[A] B) ≃ₐ[B] Bhat := by
  intro Ahat B Bhat
  let e : Ahat ⊗[A] B ≃ₐ[Ahat] Bhat :=
    iteratedRadicalCompletionBaseChangeAlgEquiv n a
  intro sharedOwner5 sharedOwner6
  refine AlgEquiv.ofCommutes (R := B) e.toRingEquiv fun b ↦ ?_
  change e ((Algebra.TensorProduct.includeRight :
    B →ₐ[A] Ahat ⊗[A] B) b) =
      e ((Algebra.TensorProduct.includeRight :
        B →ₐ[A] Ahat ⊗[A] B) b)
  rfl

/-- Completion base change is faithfully flat over the original iterated
radical.  This is ordinary faithful-flat base change, transported through
the canonical radical coordinates. -/
theorem faithfullyFlat_iteratedRadicalCompletion
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    Module.FaithfullyFlat B Bhat := by
  intro Ahat B Bhat sharedOwner1
  let : Module.FaithfullyFlat A Ahat :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Algebra B (Ahat ⊗[A] B) :=
    Algebra.TensorProduct.rightAlgebra
  let eComm : (B ⊗[A] Ahat) ≃ₐ[B] (Ahat ⊗[A] B) :=
    AlgEquiv.ofCommutes (R := B) (Algebra.TensorProduct.comm A B Ahat).toRingEquiv
      fun b ↦ Algebra.TensorProduct.comm_tmul A b (1 : Ahat)
  let e : (B ⊗[A] Ahat) ≃ₐ[B] Bhat :=
    eComm.trans (iteratedRadicalCompletionRightAlgEquiv n a)
  exact Module.FaithfullyFlat.of_linearEquiv
    (R := B) (M := B ⊗[A] Ahat) e.symm.toLinearEquiv

/-- The two coefficient maps into the completed iterated radical agree. -/
theorem iteratedRadicalCompletion_algebraMap_comp_apply
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (x : A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    algebraMap B Bhat (algebraMap A B x) =
      algebraMap Ahat Bhat (algebraMap A Ahat x) := by
  intro Ahat B Bhat sharedOwner1
  let e : Ahat ⊗[A] B ≃ₐ[Ahat] Bhat :=
    iteratedRadicalCompletionBaseChangeAlgEquiv n a
  change e (1 ⊗ₜ[A] algebraMap A B x) =
    algebraMap Ahat Bhat (algebraMap A Ahat x)
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact e.commutes (algebraMap A Ahat x)

/-- Completion of a conditional iterated radical preserves its closed point:
the maximal ideal maps onto the completed maximal ideal and the induced
residue-field map is bijective.

This pair is the exact input required by completion pushout and same-prime
finite-etale consumers.  Exponent-one stages may have arbitrary radicands. -/
theorem
    iteratedRadicalCompletion_closedPointGeometry_of_mem_or_eq_one
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (hstage : ∀ i,
      a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let hstageHat : ∀ i,
        algebraMap A Ahat (a i) ∈ IsLocalRing.maximalIdeal Ahat ∨
          n i = 1 := fun i ↦ by
      rcases hstage i with ha | hOne
      · left
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem (algebraMap A Ahat) ha
      · exact Or.inr hOne
    let : IsLocalRing B :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n a hn hstage
    let : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n _ hn hstageHat
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    let : Module.FaithfullyFlat B Bhat :=
      faithfullyFlat_iteratedRadicalCompletion n a
    (IsLocalRing.maximalIdeal B).map (algebraMap B Bhat) =
        IsLocalRing.maximalIdeal Bhat ∧
      Function.Bijective
        (IsLocalRing.ResidueField.map (algebraMap B Bhat)) := by
  intro Ahat B Bhat hstageHat localB localBhat algB flatB
  let T := Ahat ⊗[A] B
  let : Module.FaithfullyFlat A B :=
    faithfullyFlat_iteratedRadical n a hn
  let : Module.FaithfullyFlat A Ahat :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let e : T ≃ₐ[B] Bhat := iteratedRadicalCompletionRightAlgEquiv n a
  let q := IsLocalRing.maximalIdeal B
  let qT := q.map (algebraMap B T)
  have hqTmax : qT.IsMaximal :=
    tensorProduct_map_isMaximal_of_residueFieldMap_bijective
      (R := A) (R' := Ahat) (S := B) q
      AdicCompletion.maximalIdeal_eq_map.symm
      (AdicCompletion.residueField_map_bijective A)
  have hmapMax : (qT.map e.toRingEquiv.toRingHom).IsMaximal :=
    hqTmax.map_bijective e.toRingEquiv.toRingHom e.bijective
  have hmap : qT.map e.toRingEquiv.toRingHom =
      q.map (algebraMap B Bhat) := by
    rw [Ideal.map_map]
    congr 1
  rw [hmap] at hmapMax
  refine ⟨IsLocalRing.eq_maximalIdeal hmapMax, ?_⟩
  have : Module.FaithfullyFlat Ahat Bhat :=
    faithfullyFlat_iteratedRadical n _ hn
  have hdiagram (y : IsLocalRing.ResidueField A) :
      IsLocalRing.ResidueField.map (algebraMap B Bhat)
          (IsLocalRing.ResidueField.map (algebraMap A B) y) =
        IsLocalRing.ResidueField.map (algebraMap Ahat Bhat)
          (IsLocalRing.ResidueField.map (algebraMap A Ahat) y) := by
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective y
    simp only [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue Bhat)
      (iteratedRadicalCompletion_algebraMap_comp_apply n a t)
  constructor
  · exact (IsLocalRing.ResidueField.map (algebraMap B Bhat)).injective
  · intro z
    obtain ⟨x, hx⟩ :=
      (residueFieldMap_bijective_iteratedRadical_of_mem_or_eq_one
        n (fun i ↦ algebraMap A Ahat (a i)) hn hstageHat).2 z
    obtain ⟨y, hy⟩ :=
      (AdicCompletion.residueField_map_bijective A).2 x
    refine ⟨IsLocalRing.ResidueField.map (algebraMap A B) y, ?_⟩
    calc
      IsLocalRing.ResidueField.map (algebraMap B Bhat)
          (IsLocalRing.ResidueField.map (algebraMap A B) y) =
          IsLocalRing.ResidueField.map (algebraMap Ahat Bhat)
            (IsLocalRing.ResidueField.map (algebraMap A Ahat) y) :=
        hdiagram y
      _ = IsLocalRing.ResidueField.map (algebraMap Ahat Bhat) x := by
        rw [hy]
      _ = z := hx

/-- The natural map from an iterated radical to the same radical after
maximal-adic completion induces an isomorphism on residue fields. -/
theorem residueFieldMap_bijective_iteratedRadicalCompletion
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let haHat : ∀ i, algebraMap A Ahat (a i) ∈
        IsLocalRing.maximalIdeal Ahat := fun i ↦ by
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem (algebraMap A Ahat) (ha i)
    let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
    let : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical n _ hn haHat
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    let : Module.FaithfullyFlat B Bhat :=
      faithfullyFlat_iteratedRadicalCompletion n a
    Function.Bijective
      (IsLocalRing.ResidueField.map (algebraMap B Bhat)) := by
  exact (iteratedRadicalCompletion_closedPointGeometry_of_mem_or_eq_one
    n a hn (fun i ↦ Or.inl (ha i))).2

/-- The original closed-point ideal extends exactly to the closed-point
ideal of the completed iterated radical. -/
theorem maximalIdeal_map_iteratedRadicalCompletion
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let haHat : ∀ i, algebraMap A Ahat (a i) ∈
        IsLocalRing.maximalIdeal Ahat := fun i ↦ by
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem (algebraMap A Ahat) (ha i)
    let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
    let : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical n _ hn haHat
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    (IsLocalRing.maximalIdeal B).map (algebraMap B Bhat) =
      IsLocalRing.maximalIdeal Bhat := by
  exact (iteratedRadicalCompletion_closedPointGeometry_of_mem_or_eq_one
    n a hn (fun i ↦ Or.inl (ha i))).1

/-- Complete a conditional iterated root cover, base-change a finite etale
algebra, and transport a specified closed prime.  Inactive exponent-one
stages impose no closed-point condition on their radicands. -/
theorem
    finiteEtale_closedPrime_iteratedRadicalCompletion_of_mem_or_eq_one
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (hstage : ∀ i,
      a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let hstageHat : ∀ i,
        algebraMap A Ahat (a i) ∈ IsLocalRing.maximalIdeal Ahat ∨
          n i = 1 := fun i ↦ by
      rcases hstage i with ha | hOne
      · left
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem (algebraMap A Ahat) ha
      · exact Or.inr hOne
    let : IsLocalRing B :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n a hn hstage
    let : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n _ hn hstageHat
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    ∀ {E : Type u} [CommRing E] [Algebra B E]
      [Module.Finite B E] [Algebra.Etale B E],
      ∀ (q : Ideal E) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        let Ehat := Bhat ⊗[B] E
        let : Algebra Bhat Ehat := Algebra.TensorProduct.leftAlgebra
        let : Algebra E Ehat := Algebra.TensorProduct.rightAlgebra
        let qhat := q.map (algebraMap E Ehat)
        qhat.IsMaximal ∧
          qhat.LiesOver (IsLocalRing.maximalIdeal Bhat) ∧
          Module.Finite Bhat Ehat ∧ Algebra.Etale Bhat Ehat := by
  intro Ahat B Bhat hstageHat localB localBhat algB E _ _ _ _ q _ _
  let : Module.FaithfullyFlat B Bhat :=
    faithfullyFlat_iteratedRadicalCompletion n a
  let Ehat := Bhat ⊗[B] E
  have hqmax : q.IsMaximal := by
    let : Algebra.IsIntegral B E := Algebra.IsIntegral.of_finite B E
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under
      (R := B) (S := E) q
    rw [← q.over_def (IsLocalRing.maximalIdeal B)]
    exact IsLocalRing.maximalIdeal.isMaximal B
  let : q.IsMaximal := hqmax
  let : Algebra Bhat Ehat := Algebra.TensorProduct.leftAlgebra
  let : Algebra E Ehat := Algebra.TensorProduct.rightAlgebra
  let qhat := q.map (algebraMap E Ehat)
  have closed := iteratedRadicalCompletion_closedPointGeometry_of_mem_or_eq_one n a hn hstage
  have hgeom : qhat.IsMaximal ∧
      qhat.LiesOver (IsLocalRing.maximalIdeal Bhat) :=
    tensorProduct_map_liesOver_maximalIdeal_of_residueFieldMap_bijective
      (R := B) (R' := Bhat) (S := E) q
      closed.1 closed.2
  exact ⟨hgeom.1, hgeom.2, inferInstance, inferInstance⟩

/-- Complete a local iterated radical, base-change a finite etale algebra,
and transport a specified original closed prime.  The resulting ideal is
defined by exact extension, is maximal, lies over the completed closed
point, and lives in a finite etale algebra over the completed radical.

No domain or branch-prime assertion about the completed height-two ring is
needed. -/
theorem finiteEtale_closedPrime_iteratedRadicalCompletion
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let haHat : ∀ i, algebraMap A Ahat (a i) ∈
        IsLocalRing.maximalIdeal Ahat := fun i ↦ by
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem (algebraMap A Ahat) (ha i)
    letI : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
    letI : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical n _ hn haHat
    letI : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    ∀ {E : Type u} [CommRing E] [Algebra B E]
      [Module.Finite B E] [Algebra.Etale B E],
      ∀ (q : Ideal E) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        let Ehat := Bhat ⊗[B] E
        letI : Algebra Bhat Ehat := Algebra.TensorProduct.leftAlgebra
        letI : Algebra E Ehat := Algebra.TensorProduct.rightAlgebra
        let qhat := q.map (algebraMap E Ehat)
        qhat.IsMaximal ∧
          qhat.LiesOver (IsLocalRing.maximalIdeal Bhat) ∧
          Module.Finite Bhat Ehat ∧ Algebra.Etale Bhat Ehat := by
  dsimp only
  intro E _ _ _ _ q _ _
  exact finiteEtale_closedPrime_iteratedRadicalCompletion_of_mem_or_eq_one
    n a hn (fun i ↦ Or.inl (ha i)) q

/-- Exact extension preserves uniqueness of a specified closed prime after
completion of a conditional iterated root cover. -/
theorem
    unique_closedPrime_iteratedRadicalCompletion_of_mem_or_eq_one
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (hstage : ∀ i,
      a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let hstageHat : ∀ i,
        algebraMap A Ahat (a i) ∈ IsLocalRing.maximalIdeal Ahat ∨
          n i = 1 := fun i ↦ by
      rcases hstage i with ha | hOne
      · left
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem (algebraMap A Ahat) ha
      · exact Or.inr hOne
    let : IsLocalRing B :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n a hn hstage
    let : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n _ hn hstageHat
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    ∀ {E : Type u} [CommRing E] [Algebra B E]
      [Module.Finite B E],
      ∀ (q : Ideal E) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        (∀ Q : Ideal E, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal B) → Q = q) →
        let Ehat := Bhat ⊗[B] E
        let : Algebra Bhat Ehat := Algebra.TensorProduct.leftAlgebra
        let : Algebra E Ehat := Algebra.TensorProduct.rightAlgebra
        let qhat := q.map (algebraMap E Ehat)
        ∀ Qhat : Ideal Ehat, Qhat.IsPrime →
          Qhat.LiesOver (IsLocalRing.maximalIdeal Bhat) → Qhat = qhat := by
  intro Ahat B Bhat hstageHat localB localBhat algB E _ _ _ q _ _ hunique
  let : Module.FaithfullyFlat B Bhat :=
    faithfullyFlat_iteratedRadicalCompletion n a
  let Ehat := Bhat ⊗[B] E
  let : Algebra Bhat Ehat := Algebra.TensorProduct.leftAlgebra
  let : Algebra E Ehat := Algebra.TensorProduct.rightAlgebra
  let qhat := q.map (algebraMap E Ehat)
  let : Algebra.IsIntegral B E := Algebra.IsIntegral.of_finite B E
  have hqMax : q.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under
      (R := B) (S := E) q
    rw [← q.over_def (IsLocalRing.maximalIdeal B)]
    exact IsLocalRing.maximalIdeal.isMaximal B
  let : q.IsMaximal := hqMax
  have closed := iteratedRadicalCompletion_closedPointGeometry_of_mem_or_eq_one n a hn hstage
  have hqhatMax : qhat.IsMaximal :=
    tensorProduct_map_isMaximal_of_residueFieldMap_bijective
      (R := B) (R' := Bhat) (S := E) q
      closed.1 closed.2
  intro _ _ _ _ Qhat hQhatPrime hQhatOver
  let : Qhat.IsPrime := hQhatPrime
  let : Qhat.LiesOver (IsLocalRing.maximalIdeal Bhat) := hQhatOver
  let Q := Qhat.comap (algebraMap E Ehat)
  have hQPrime : Q.IsPrime := Ideal.IsPrime.comap (algebraMap E Ehat)
  have hQhatComap :
      Qhat.comap (algebraMap Bhat Ehat) =
        IsLocalRing.maximalIdeal Bhat := by
    simpa only [Ideal.under_def] using hQhatOver.over.symm
  have hQOver : Q.LiesOver (IsLocalRing.maximalIdeal B) := by
    apply Ideal.LiesOver.mk
    symm
    change (Qhat.comap (algebraMap E Ehat)).comap (algebraMap B E) =
        IsLocalRing.maximalIdeal B
    rw [Ideal.comap_comap]
    rw [← IsScalarTower.algebraMap_eq B E Ehat]
    rw [IsScalarTower.algebraMap_eq B Bhat Ehat]
    rw [← Ideal.comap_comap]
    rw [hQhatComap]
    rw [← closed.1]
    exact Ideal.comap_map_eq_self_of_faithfullyFlat
      (A := B) (B := Bhat) (IsLocalRing.maximalIdeal B)
  have hQeq : Q = q := hunique Q hQPrime hQOver
  have hqhat_le : qhat ≤ Qhat := by
    rw [Ideal.map_le_iff_le_comap]
    change q ≤ Q
    exact hQeq.symm.le
  exact (hqhatMax.eq_of_le hQhatPrime.ne_top hqhat_le).symm

/-- The exact extension of a unique closed prime in a finite algebra remains
the unique closed prime after completing an iterated positive root cover. -/
theorem unique_closedPrime_iteratedRadicalCompletion
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let B := iteratedRadical A r n a
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let haHat : ∀ i, algebraMap A Ahat (a i) ∈
        IsLocalRing.maximalIdeal Ahat := fun i ↦ by
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem (algebraMap A Ahat) (ha i)
    let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
    let : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical n _ hn haHat
    let : Algebra B Bhat := iteratedRadicalCompletionAlgebra n a
    ∀ {E : Type u} [CommRing E] [Algebra B E]
      [Module.Finite B E],
      ∀ (q : Ideal E) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        (∀ Q : Ideal E, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal B) → Q = q) →
        let Ehat := Bhat ⊗[B] E
        let : Algebra Bhat Ehat := Algebra.TensorProduct.leftAlgebra
        let : Algebra E Ehat := Algebra.TensorProduct.rightAlgebra
        let qhat := q.map (algebraMap E Ehat)
        ∀ Qhat : Ideal Ehat, Qhat.IsPrime →
          Qhat.LiesOver (IsLocalRing.maximalIdeal Bhat) → Qhat = qhat := by
  dsimp only
  intro E _ _ _ q _ _ hunique
  exact unique_closedPrime_iteratedRadicalCompletion_of_mem_or_eq_one
    n a hn (fun i ↦ Or.inl (ha i)) q hunique

end EtaleFundamentalGroups.Kummer

end
