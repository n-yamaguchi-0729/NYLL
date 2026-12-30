/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Polynomial

/-!
# Detecting a full symmetric Galois action

A factorization by distinct roots in a normal extension, with all
permutations realized by automorphisms, identifies the Galois action
on the roots in the polynomial's own splitting field.
-/

@[expose] public section

namespace HilbertianFields.Symmetric

open Polynomial

variable {ι F E : Type*} [Fintype ι] [Field F] [Field E] [Algebra F E]

/-- If a normal overfield realizes all permutations of the distinct roots
and its full Galois group acts faithfully on them, the polynomial has
full symmetric group with its natural action. -/
theorem exists_equivariant_gal_of_prod [Normal F E] {p : F[X]} (r : ι → E)
    (hr : Function.Injective r) (hp : p.map (algebraMap F E) = ∏ i, (X - C (r i)))
    (e : Equiv.Perm ι ≃* Gal(E/F)) (ha : ∀ σ i, e σ (r i) = r (σ i)) :
    p.Separable ∧ ∃ (d : Equiv.Perm ι ≃* p.Gal) (w : ι ≃ p.rootSet p.SplittingField),
      ∀ (σ : Equiv.Perm ι) (i : ι), w (σ i) = d σ • w i := by
  have hs : p.Separable := by
    rw [← separable_map (algebraMap F E), hp]
    exact separable_prod_X_sub_C_iff.mpr hr
  have : Fact (p.map (algebraMap F E)).Splits := by
    rw [hp]
    exact ⟨Splits.prod fun _ _ => Splits.X_sub_C _⟩
  have hset : Set.range r = p.rootSet E := by
    ext x
    rw [mem_rootSet_of_ne hs.ne_zero, ← eval_map_algebraMap, hp, eval_prod,
      Finset.prod_eq_zero_iff]
    simp only [Set.mem_range, Finset.mem_univ, true_and, eval_sub, eval_X,
      eval_C, sub_eq_zero, eq_comm (a := x)]
  let w := (Equiv.ofInjective r hr).trans (Equiv.subtypeEquivRight (Set.ext_iff.mp hset))
  refine ⟨hs, exists_equivariant_gal p e.symm w (fun g i => ?_)⟩
  change g (r i) = r (e.symm g i)
  rw [← ha, e.apply_symm_apply]

end HilbertianFields.Symmetric
