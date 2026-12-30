/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Transfer
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Cofinite

/-!
# Exceptional specializations for an irreducibility test

A test over an extension of constants that works at every generic
parameter also works at the ground-field points outside a finite set.
The exception polynomial is defined over the ground field.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Filter Polynomial

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem exists_germ_embedding {I : Type u} {D : Ultrafilter I}
    (hD : D.toFilter ≤ cofinite) {x : I → L} (hx : Function.Injective x) :
    ∃ j : L[X] →+* Germ D.toFilter L, Function.Injective j ∧
      ∀ p, j p = Germ.coeRingHom D.toFilter (fun i ↦ p.eval (x i)) := by
  let e : L[X] →+* (I → L) := RingHom.pi fun i ↦ evalRingHom (x i)
  let j := (Germ.coeRingHom D.toFilter).comp e
  refine ⟨j, (injective_iff_map_eq_zero j).mpr ?_, fun _ ↦ rfl⟩
  intro p hp
  by_contra hn
  have h₁ : ∀ᶠ i in D.toFilter, p.eval (x i) = 0 := Germ.coe_eq.mp hp
  have h₂ : ∀ᶠ i in D.toFilter, ¬p.IsRoot (x i) :=
    hD ((finite_setOfPred_isRoot hn).preimage hx.injOn).compl_mem_cofinite
  obtain ⟨i, hi, hi'⟩ := (h₁.and h₂).exists
  exact hi' hi

private theorem irreducible_of_scalar_extension {p : K[X]}
    (h : Irreducible (p.map (algebraMap K L))) : Irreducible p := by
  have hprim := (isPrimitive_iff_ne_zero p).mpr
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mp h.ne_zero)
  exact hprim.irreducible_of_irreducible_map_of_injective (algebraMap K L).injective h

/-- A generic implication from an irreducibility test over the larger
constant field fails at only finitely many ground-field points. -/
theorem finite_exceptional_specializations (g : K[X][X]) (hd : 0 < g.natDegree)
    (s : Finset K[X][X])
    (hgen : ∀ (A : Type u) [Field A] (j : L[X] →+* A), Function.Injective j →
      Irreducible (g.map (j.comp (mapRingHom (algebraMap K L)))) →
      ∀ f ∈ s, Irreducible (f.map (j.comp (mapRingHom (algebraMap K L))))) :
    {a : K | Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) ∧
      ¬∀ f ∈ s, Irreducible (f.map (evalRingHom a))}.Finite := by
  let B := {a : K | Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) ∧
    ¬∀ f ∈ s, Irreducible (f.map (evalRingHom a))}
  by_contra hn
  have : Infinite B := Set.Infinite.to_subtype hn
  let D : Ultrafilter B := Ultrafilter.of cofinite
  obtain ⟨j, hj, hv⟩ := exists_germ_embedding (D := D) (Ultrafilter.of_le _)
    ((algebraMap K L).injective.comp (Subtype.val_injective (p := fun a ↦ a ∈ B)))
  let k := j.comp (mapRingHom (algebraMap K L))
  let e := fun a : B ↦ (algebraMap K L).comp (evalRingHom a.val)
  have hk : Function.Injective k :=
    hj.comp (Polynomial.map_injective _ (algebraMap K L).injective)
  have hc (f : K[X][X]) (n : ℕ) :
      (f.map k).coeff n = Germ.coeRingHom D.toFilter (fun a ↦ (f.map (e a)).coeff n) := by
    simp only [k, e, coeff_map, RingHom.comp_apply, hv, Function.comp_apply,
      coe_mapRingHom, eval_map, eval₂_at_apply, coe_evalRingHom]
  have hi : Irreducible (g.map k) := irreducible_of_eventually_irreducible _ _
    (hc g) g.natDegree (fun _ ↦ natDegree_map_le)
    (by rw [natDegree_map_eq_of_injective hk]; exact hd)
    (Eventually.of_forall fun a ↦ a.property.1)
  have he : ∀ᶠ a in D.toFilter, ∀ f ∈ s, Irreducible (f.map (e a)) :=
    (eventually_all_finite s.finite_toSet).mpr fun f hf ↦
      eventually_irreducible_of_coeff _ _ (hc f) f.natDegree (fun _ ↦ natDegree_map_le)
        (hgen _ j hj hi f hf)
  obtain ⟨a, ha⟩ := he.exists
  apply a.property.2
  intro f hf
  apply irreducible_of_scalar_extension (L := L)
  rw [Polynomial.map_map]
  exact ha f hf

/-- An irreducibility test over the extended constants yields a single
nonzero ground-field polynomial cutting out all exceptional parameters. -/
theorem exists_exceptional_polynomial (g : K[X][X]) (hd : 0 < g.natDegree)
    (s : Finset K[X][X])
    (hgen : ∀ (A : Type u) [Field A] (j : L[X] →+* A), Function.Injective j →
      Irreducible (g.map (j.comp (mapRingHom (algebraMap K L)))) →
      ∀ f ∈ s, Irreducible (f.map (j.comp (mapRingHom (algebraMap K L))))) :
    ∃ q : K[X], q ≠ 0 ∧ ∀ a : K, q.eval a ≠ 0 →
      Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) →
      ∀ f ∈ s, Irreducible (f.map (evalRingHom a)) := by
  classical
  have h := finite_exceptional_specializations g hd s hgen
  refine ⟨∏ b ∈ h.toFinset, (X - C b),
    Finset.prod_ne_zero_iff.mpr (fun b _ ↦ X_sub_C_ne_zero b), ?_⟩
  intro a ha hi
  by_contra hn
  apply ha
  rw [eval_prod]
  exact Finset.prod_eq_zero (h.mem_toFinset.mpr ⟨hi, hn⟩)
    (by rw [eval_sub, eval_X, eval_C, sub_self])

end HilbertianFields.Haran
