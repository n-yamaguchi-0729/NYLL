/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Sequence
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.SplittingField
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Stability

/-!
# Linearly disjoint realizations of stable Galois groups

For each polynomial family it suffices that the generic Galois group
has unchanged order after extension to the finite compositum already
constructed. In particular we can work with a given finite extension
of the ground field, without a separability assumption on that extension.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField Polynomial

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- On a Hilbert set the specialized splitting field has the generic
Galois group and is linearly disjoint from the prescribed finite extension. -/
theorem eventually_exists_galoisExtension_disjoint [Infinite K]
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    {ι : Type*} {f : Polynomial (MvPolynomial ι K)}
    (hs : (genericPolynomial f).Separable)
    (hstable : Nat.card (genericPolynomial (f.map (MvPolynomial.map (algebraMap K E)))).Gal =
      Nat.card (genericPolynomial f).Gal) :
    ∀ᶠ a in hilbertFilter K ι, (f.map (MvPolynomial.eval a)).natDegree = f.natDegree ∧
      ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
        Nonempty (Gal(L/K) ≃* (genericPolynomial f).Gal) ∧
          IsSplittingField K L (f.map (MvPolynomial.eval a)) ∧ L.LinearDisjoint E := by
  filter_upwards [eventually_galois_stable_specialization hs hstable] with a ha
  obtain ⟨hd, hq, ⟨e⟩, hc⟩ := ha
  let q := f.map (MvPolynomial.eval a)
  let L := adjoin K (q.rootSet Ω)
  have hsp : (q.map (algebraMap K Ω)).Splits := IsSepClosed.splits_codomain q hq
  have hL : IsSplittingField K L q := adjoin_rootSet_isSplittingField hsp
  exact ⟨hd, L, IsSplittingField.finiteDimensional L q, IsGalois.of_separable_splitting_field hq,
    ⟨(IsSplittingField.algEquiv L q).autCongr.trans e⟩, hL,
    linearDisjoint_adjoin_rootSet_of_card E hq hsp hc⟩

variable {ι : Type} [Finite ι]

/-- Realize the generic group linearly disjointly from a prescribed extension.
It suffices to test stability over this one extension. -/
theorem IsHilbertian.exists_galoisExtension_disjoint_of_stable (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (f : Polynomial (MvPolynomial ι K)) (hs : (genericPolynomial f).Separable)
    (hstable : Nat.card (genericPolynomial (f.map (MvPolynomial.map (algebraMap K E)))).Gal =
      Nat.card (genericPolynomial f).Gal) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* (genericPolynomial f).Gal) ∧ L.LinearDisjoint E := by
  have := hK.infinite
  have := isHilbertian_iff_neBot.mp hK ι
  obtain ⟨_, _, L, hf, hg, he, _, hd⟩ :=
    (eventually_exists_galoisExtension_disjoint E hs hstable).exists
  exact ⟨L, hf, hg, he, hd⟩

/-- Repeatedly realize a stable Galois group, also allowing an empty parameter type. -/
theorem IsHilbertian.exists_linearlyDisjoint_sequence_of_stable (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (f : Polynomial (MvPolynomial ι K)) (hs : (genericPolynomial f).Separable)
    (hstable : ∀ (F : IntermediateField K Ω) [FiniteDimensional K F],
      Nat.card (genericPolynomial (f.map (MvPolynomial.map (algebraMap K F)))).Gal =
        Nat.card (genericPolynomial f).Gal) :
    ∃ L : ℕ → IntermediateField K Ω, ∀ n, FiniteDimensional K (L n) ∧ IsGalois K (L n) ∧
      Nonempty (Gal((L n)/K) ≃* (genericPolynomial f).Gal) ∧
        (L n).LinearDisjoint ↥(E ⊔ ⨆ j < n, L j) := by
  let P (_ : ℕ) (L : IntermediateField K Ω) :=
    IsGalois K L ∧ Nonempty (Gal(L/K) ≃* (genericPolynomial f).Gal)
  have h (n : ℕ) (F : IntermediateField K Ω) [FiniteDimensional K F] :
      ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ P n L ∧ L.LinearDisjoint F := by
    obtain ⟨L, hf, hg, he, hd⟩ :=
      hK.exists_galoisExtension_disjoint_of_stable F f hs (hstable F)
    exact ⟨L, hf, ⟨hg, he⟩, hd⟩
  obtain ⟨L, hL⟩ := exists_linearlyDisjoint_sequence E P h
  exact ⟨L, fun n => ⟨(hL n).1, (hL n).2.1.1, (hL n).2.1.2, (hL n).2.2⟩⟩

private theorem exists_notMem_of_eventually [Nonempty ι] (hK : IsHilbertian K)
    {P : (ι → K) → Prop} (hp : ∀ᶠ a in hilbertFilter K ι, P a) (s : Finset (ι → K)) :
    ∃ a ∉ s, P a := by
  classical
  obtain ⟨t, q, hq, ht, hsub⟩ := mem_hilbertFilter_iff.mp hp
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a, ha, hi⟩ := hK.exists_notMem hq ht i (s.image fun a => a i)
  exact ⟨a, fun h => hi (Finset.mem_image_of_mem (fun b => b i) h), hsub ha⟩

private theorem exists_aeval_eq_zero_of_isSplittingField
    (F : Type*) [Field F] [Algebra K F] {q : K[X]}
    (hs : IsSplittingField K F q) (hd : 0 < q.natDegree) :
    ∃ b : F, aeval b q = 0 := by
  have hd' : 0 < (q.map (algebraMap K F)).natDegree := by rw [natDegree_map]; exact hd
  obtain ⟨b, hb⟩ := (IsSplittingField.splits F q).exists_eval_eq_zero
    (natDegree_pos_iff_degree_pos.mp hd').ne'
  exact ⟨b, (eval_map_algebraMap q b).symm.trans hb⟩

/-- Fried–Jarden, Lemma 18.2.6. A sequence of stable polynomial families has
specializations at distinct parameter tuples, with roots in their linearly
disjoint splitting fields and all generic Galois groups preserved.
Positive degree suffices in place of generic irreducibility. -/
theorem IsHilbertian.exists_linearlyDisjoint_specializations [Nonempty ι]
    (hK : IsHilbertian K) (E : IntermediateField K Ω) [FiniteDimensional K E]
    (f : ℕ → Polynomial (MvPolynomial ι K)) (hs : ∀ n, (genericPolynomial (f n)).Separable)
    (hd : ∀ n, 0 < (f n).natDegree)
    (hstable : ∀ n (F : IntermediateField K Ω) [FiniteDimensional K F],
      Nat.card (genericPolynomial ((f n).map (MvPolynomial.map (algebraMap K F)))).Gal =
        Nat.card (genericPolynomial (f n)).Gal) :
    ∃ (a : ℕ → ι → K) (L : ℕ → IntermediateField K Ω), Function.Injective a ∧
      ∀ n, FiniteDimensional K (L n) ∧ IsGalois K (L n) ∧
        Nonempty (Gal((L n)/K) ≃* (genericPolynomial (f n)).Gal) ∧
        IsSplittingField K (L n) ((f n).map (MvPolynomial.eval (a n))) ∧
        (∃ b : L n, aeval b ((f n).map (MvPolynomial.eval (a n))) = 0) ∧
        (L n).LinearDisjoint ↥(E ⊔ ⨆ j < n, L j) := by
  have := hK.infinite
  let P (n : ℕ) (a : ι → K) (L : IntermediateField K Ω) :=
    IsGalois K L ∧ Nonempty (Gal(L/K) ≃* (genericPolynomial (f n)).Gal) ∧
      IsSplittingField K L ((f n).map (MvPolynomial.eval a)) ∧
        ∃ b : L, aeval b ((f n).map (MvPolynomial.eval a)) = 0
  have h (n : ℕ) (F : IntermediateField K Ω) [FiniteDimensional K F] (s : Finset (ι → K)) :
      ∃ a ∉ s, ∃ L : IntermediateField K Ω,
        FiniteDimensional K L ∧ P n a L ∧ L.LinearDisjoint F := by
    obtain ⟨a, ha, hdeg, L, hf, hg, he, hsp, hl⟩ := exists_notMem_of_eventually hK
      (eventually_exists_galoisExtension_disjoint F (hs n) (hstable n F)) s
    exact ⟨a, ha, L, hf, ⟨hg, he, hsp,
      exists_aeval_eq_zero_of_isSplittingField L hsp (hdeg.symm ▸ hd n)⟩, hl⟩
  obtain ⟨a, L, ha, hL⟩ := exists_linearlyDisjoint_sequence_with_witnesses E P h
  refine ⟨a, L, ha, fun n => ?_⟩
  obtain ⟨hf, ⟨hg, he, hsp, hb⟩, hl⟩ := hL n
  exact ⟨hf, hg, he, hsp, hb, hl⟩

end HilbertianFields
