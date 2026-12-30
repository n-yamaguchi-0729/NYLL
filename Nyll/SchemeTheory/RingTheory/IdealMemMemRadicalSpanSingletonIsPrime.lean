/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.FiniteType
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Localization.FractionRing
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPrimeThroughPoints
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-!
# A principal irreducible hypersurface through two closed points

Use a three-section linear system. For an ideal of height at least two
choose a closed point outside its zero set, then take a two-generated
subideal of height two vanishing also at that point. A third section
nonvanishing there supplies the extra direction for Stacks 0G4F.

The affine divisor and rational parameter APIs are from
`StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPrimeThroughPoints`.
-/

@[expose] public section

universe u v

open AlgebraicGeometry Stacks.Bertini Stacks.Bertini.AffineFamily

namespace Ideal

section Parameters

variable {R : Type*} [CommRing R]

private theorem deep_intersection {I J : Ideal R} (hi : 2 ≤ I.height) (hj : 2 ≤ J.height) :
    2 ≤ (I ⊓ J).height := by
  rw [height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hp => ?_
  by_cases incl : I ≤ P
  · exact hi.trans (height_mono incl)
  obtain ⟨x, hx, nx⟩ := Set.not_subset.mp (show ¬(I : Set R) ⊆ P from incl)
  apply hj.trans
  apply height_mono
  intro y hy
  exact (hp.isPrime.mem_or_mem (hp.le ⟨I.mul_mem_right y hx, J.mul_mem_left x hy⟩)).resolve_left nx

private theorem pair_of_height [IsNoetherianRing R] (I : Ideal R)
    (hi : 2 ≤ I.height) (ne : I ≠ ⊤) :
    ∃ a ∈ I, ∃ b ∈ I, 2 ≤ (span {a, b}).height := by
  classical
  obtain ⟨J, le, rank, depth⟩ := exists_spanRank_le_and_le_height_of_le_height I 2
    (by exact_mod_cast hi)
  have fg : (J : Submodule R R).FG := IsNoetherian.noetherian J
  rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr fg] at rank
  have size : J.spanFinrank = 2 := by
    apply le_antisymm
    · exact_mod_cast rank
    · have := depth.trans (J.height_le_spanFinrank
        (fun e => ne (top_le_iff.mp (e.ge.trans le))))
      exact_mod_cast this
  let s := (Submodule.FG.finite_generators fg).toFinset
  have eq : span (s : Set R) = J := by
    rw [show (s : Set R) = Submodule.generators J from
      (Submodule.FG.finite_generators fg).coe_toFinset]
    exact Submodule.span_generators J
  have card : s.card = 2 := by
    change (Submodule.FG.finite_generators fg).toFinset.card = 2
    rw [← Set.ncard_eq_toFinset_card (hs := (Submodule.FG.finite_generators fg)),
      Submodule.FG.generators_ncard fg, size]
  obtain ⟨a, b, _, pair⟩ := Finset.card_eq_two.mp card
  rw [pair, Finset.coe_insert, Finset.coe_singleton] at eq
  have both := span_le.mp (eq.le.trans le)
  refine ⟨a, both (Set.mem_insert _ _), b, both (Set.mem_insert_of_mem _ rfl), ?_⟩
  rw [eq]
  exact_mod_cast depth

private theorem witness [IsNoetherianRing R] (I M : Ideal R) [M.IsPrime]
    (hi : 2 ≤ I.height) (hm : 2 ≤ M.height) :
    ∃ a ∈ I, ∃ b ∈ I, 2 ≤ (span {a, b}).height ∧
      ∃ p ∈ (span {a, b}).minimalPrimes, p ≤ M ∧ p.height = 2 := by
  classical
  obtain ⟨a, ha, b, hb, depth⟩ := pair_of_height (I ⊓ M) (deep_intersection hi hm)
    (ne_top_of_le_ne_top IsPrime.ne_top' inf_le_right)
  obtain ⟨p, hp, le⟩ := exists_minimalPrimes_le
    (show span {a, b} ≤
      M from span_le.mpr (Set.insert_subset ha.2 (Set.singleton_subset_iff.mpr hb.2)))
  refine ⟨a, ha.1, b, hb.1, depth, p, hp, le, le_antisymm ?_ (depth.trans (height_mono hp.le))⟩
  have bound := height_le_card_of_mem_minimalPrimes_span_finset (s := {a, b}) (p := p)
    (by rw [Finset.coe_insert, Finset.coe_singleton]; exact hp)
  exact bound.trans (by exact_mod_cast Finset.card_le_two)

end Parameters

section Affine

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

private theorem choose_section [Infinite k] (S : Set R) (I : Ideal R) (inc : S ⊆ I)
    [FiniteDimensional k (Submodule.span k (sectionsImage (k := k) S))] :
    let D := family (Submodule.span k (sectionsImage (k := k) S))
    D.Hypotheses → 0 < Module.finrank D.k D.V →
    ∃ f ∈ I, f ≠ 0 ∧ (span {f}).radical.IsPrime := by
  intro D hyp pos
  obtain ⟨U, nonempty, good⟩ := hyp.forGeneral_geometricallyIrreducible
  obtain ⟨c, nz, mem⟩ := D.exists_parameterPoint_mem pos U nonempty
  let v := ∑ i, c i • D.basis i
  have hv : v ≠ 0 := fun eq => nz (funext (Fintype.linearIndependent_iff.mp
    D.basis.linearIndependent c eq))
  refine ⟨(toSections R).symm (v : sections k R), toSections_symm_mem inc v.property, ?_, ?_⟩
  · intro eq
    apply hv
    exact Subtype.ext ((toSections R).symm.injective (eq.trans (toSections_symm_zero
      (k := k)).symm))
  · exact (PrimeSpectrum.isIrreducible_zeroLocus_iff _).mp
      (isIrreducible_zeroLocus_of_divisorSet _ v
        (D.isIrreducible_divisorSet_of_geometricallyIrreducible c (good k c mem c rfl)))

private theorem from_three (k : Type u) [Field k] [Algebra k R] [IsAlgClosed k] [IsDomain R]
    [Algebra.FiniteType k R]
    (I : Ideal R) {e a b : R} (he : e ∈ I) (ha : a ∈ I) (hb : b ∈ I)
    (depth : 2 ≤ (span {a, b}).height)
    (p : Ideal R) (hp : p ∈ (span {a, b}).minimalPrimes) (ep : e ∉ p) (ht : p.height = 2) :
    ∃ f ∈ I, f ≠ 0 ∧ (span {f}).radical.IsPrime := by
  classical
  let S : Set R := {e, a, b}
  have inc : S ⊆ I := Set.insert_subset he (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  have finite : S.Finite := ((Set.finite_singleton b).insert a).insert e
  let V := Submodule.span k (sectionsImage (k := k) S)
  have : FiniteDimensional k (Submodule.span k (sectionsImage (k := k) S)) :=
    FiniteDimensional.span_of_finite k (finite.image _)
  let D := family V
  let v (x : R) (h : x ∈ S) : V := ⟨toSections R x, Submodule.subset_span ⟨x, h, rfl⟩⟩
  let s := v e (Set.mem_insert _ _)
  let t := v a (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  let u := v b (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have cut (x : R) (h : x ∈ S) (q : PrimeSpectrum R) :
      q ∈ D.divisorSet (v x h) ↔ x ∈ q.asIdeal :=
    (mem_divisorSet_family V (v x h) q).trans (by
      change (toSections R).symm (toSections R x) ∈ q.asIdeal ↔ _
      rw [RingEquiv.symm_apply_apply])
  have cuts (q : PrimeSpectrum R) :
      q ∈ D.divisorSet t ∩ D.divisorSet u ↔ span {a, b} ≤ q.asIdeal := by
    change (_ ∈ D.divisorSet t ∧ _ ∈ D.divisorSet u) ↔ _
    unfold t u
    erw [cut a (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
      cut b (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),
      span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    rfl
  have contained (W : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R))
      (h : (W : Set (PrimeSpectrum R)) ⊆ D.divisorSet t ∩ D.divisorSet u) :
      span {a, b} ≤ PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum R)) :=
    (cuts _).mp (h (genericPoint_mem_irreducibleCloseds W))
  let z : PrimeSpectrum R := ⟨p, hp.isPrime⟩
  let Z := PrimeSpectrum.irreducibleClosedsOfPrime z
  have hz : z ∈ (Z : Set (PrimeSpectrum R)) := fun _ h => h
  have off : z ∉ D.divisorSet s := by
    unfold s
    rw [cut e (Set.mem_insert _ _)]
    exact ep
  apply choose_section (k := k) S I inc
  · refine {
      locallyOfFiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
      quasiCompact := inferInstance
      geometricallyIrreducible :=
        (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum k R).mpr
          inferInstance
      v₁ := s
      v₂ := t
      v₃ := u
      Z := Z
      Z_component := ⟨fun q h => (cuts q).mpr (hp.le.trans h), ?_⟩
      Z_not_subset := fun h => off (h hz)
      Z_codimension := (PrimeSpectrum.codimension_irreducibleClosedsOfPrime z).trans ht
      commonZeroSet_codimension := ?_ }
    · intro W hW zw
      let T : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) := W
      have prime : (PrimeSpectrum.vanishingIdeal (T : Set (PrimeSpectrum R))).IsPrime :=
        PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp T.isIrreducible
      have below : PrimeSpectrum.vanishingIdeal (T : Set (PrimeSpectrum R)) ≤ p :=
        fun x hx => (PrimeSpectrum.mem_vanishingIdeal _ _).mp hx z (zw hz)
      have rev := hp.2 ⟨prime, contained W hW⟩ below
      intro q hq
      change (p : Set R) ⊆ (q : PrimeSpectrum R).asIdeal
      intro x hx
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp (rev hx) q hq
    · intro W hW
      let T : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) := W
      change 2 ≤ codimension T
      rw [PrimeSpectrum.codimension_eq_height_vanishingIdeal]
      exact depth.trans (height_mono (contained T fun _ h =>
        ⟨D.commonZeroSet_subset_divisorSet t (hW h), D.commonZeroSet_subset_divisorSet u (hW h)⟩))
  · refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s, fun zero => ep ?_⟩
    have eq : toSections R e = (0 : sections k R) := congrArg (fun w : V => w.val) zero
    have e0 : e = 0 := (toSections R).injective (eq.trans (map_zero (toSections R)).symm)
    rw [e0]
    exact p.zero_mem

private theorem principal_cut (k : Type u) [Field k] [IsAlgClosed k] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (hd : 2 ≤ ringKrullDim R)
    (m n : Ideal R) [m.IsMaximal] [n.IsMaximal] :
    ∃ f ∈ m ⊓ n, f ≠ 0 ∧ (span {f}).radical.IsPrime := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have high (M : Ideal R) [M.IsMaximal] : 2 ≤ M.height := by
    have h := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim
      k R).1 M
    exact WithBot.coe_le_coe.mp (show ((2 : ℕ∞) : WithBot ℕ∞) ≤ M.height from hd.trans_eq h)
  have hi := deep_intersection (high m) (high n)
  obtain ⟨e, he, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show m ⊓ n ≠ (⊥ : Ideal R) by
      intro eq
      rw [eq, height_bot] at hi
      exact absurd hi (by decide))
  let η : PrimeSpectrum R := ⟨⊥, isPrime_bot⟩
  have mem : η ∈ PrimeSpectrum.basicOpen e := fun h => ne (mem_bot.mp h)
  obtain ⟨q, max, _, off⟩ := Stacks.Spectrum.LocalDimension.exists_isMaximal_mem
    (PrimeSpectrum.basicOpen e).isOpen mem
  change e ∉ q.asIdeal at off
  obtain ⟨a, ha, b, hb, depth, p, hp, le, ht⟩ :=
    witness _ _ hi (high q.asIdeal)
  exact from_three (k := k) _ he ha hb depth p hp (fun h => off (le h)) ht

end Affine

theorem exists_mem_and_mem_and_radical_span_singleton_isPrime
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (_hne : m₀ ≠ m₁) :
    ∃ f : A, f ∈ m₀ ∧ f ∈ m₁ ∧ f ≠ 0 ∧ (Ideal.span {f}).radical.IsPrime := by
  let F : IntermediateField k (FractionRing A) := ⊥
  let e : F ≃ₐ[k] k := IntermediateField.botEquiv k (FractionRing A)
  let _ : Algebra F A := ((algebraMap k A).comp e.toRingEquiv.toRingHom).toAlgebra
  have : IsAlgClosed F := by
    apply IsAlgClosed.of_exists_root
    intro p _ hp
    have hpos : 0 < (p.map e.toRingEquiv.toRingHom).degree := by
      rw [Polynomial.degree_map]
      exact Polynomial.degree_pos_of_irreducible hp
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hpos.ne'
    obtain ⟨y, rfl⟩ := e.surjective x
    refine ⟨y, e.injective ?_⟩
    rw [map_zero]
    exact (Polynomial.eval_map_apply (p := p) e.toRingEquiv.toRingHom y).symm.trans hx
  have : IsScalarTower k F A := IsScalarTower.of_algebraMap_eq (R := k) (S := F) (A := A) fun x =>
    congrArg (algebraMap k A) (e.commutes x).symm
  have : Algebra.FiniteType F A := Algebra.FiniteType.of_restrictScalars_finiteType k F A
  obtain ⟨f, hf, ne, prime⟩ := principal_cut F hA m₀ m₁
  exact ⟨f, hf.1, hf.2, ne, prime⟩

end Ideal
