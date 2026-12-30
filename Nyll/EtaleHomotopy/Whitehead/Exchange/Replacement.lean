/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Difference
public import Nyll.EtaleHomotopy.Whitehead.Exchange.Boundary

/-!
# Replacing a face of a singular simplex

A relative homotopy of one face pastes with constant homotopies on
the remaining faces. Homotopy extension over the simplex changes the
chosen face to the prescribed representative.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Singular

open Cell

variable {n : ℕ} {Z : TopCat.{u}}

/-- Extend a homotopy of one face, leaving every other face fixed. -/
theorem move_face (f : ambient (n + 1) ⟶ Z) (i : Fin (n + 2)) (g : ambient n ⟶ Z)
    (H : (face i ≫ f).hom.HomotopyRel g.hom (Set.range (inclusion n))) :
    ∃ f' : ambient (n + 1) ⟶ Z, face i ≫ f' = g ∧ ∀ j, j ≠ i → face j ≫ f' = face j ≫ f := by
  let G (j : Fin (n + 2)) : C(ambient n, C(I, Z)) :=
    if j = i then ContinuousMap.curry (H.toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap)
    else ⟨fun a ↦ ContinuousMap.const I ((face j ≫ f) a), by fun_prop⟩
  have hg (j) (a) (t) (ha : a ∈ Set.range (inclusion n)) : G j a t = (face j ≫ f) a := by
    by_cases he : j = i
    · subst j
      unfold G
      rw [ite_eq_left rfl]
      exact H.eq_fst t ha
    · unfold G
      rw [ite_eq_right he]
      rfl
  have hc (j k a b) (he : facet j a = facet k b) : G j a = G k b := by
    obtain rfl | hjk := eq_or_ne j k
    · rw [facet_injective _ he]
    exact ContinuousMap.ext fun t ↦ (hg _ _ t (mem_boundary_of_overlap he hjk)).trans
      ((congrArg (inclusion (n + 1) ≫ f) he).trans
        (hg _ _ t (mem_boundary_of_overlap he.symm hjk.symm)).symm)
  obtain ⟨K, hK⟩ := paste_facets G hc
  have h₀ (a) : K a 0 = f (inclusion (n + 1) a) := by
    obtain ⟨j, b, rfl⟩ := exists_facet a
    rw [hK]
    unfold G
    split
    · next he => subst j; exact H.apply_zero _
    · rfl
  obtain ⟨L, _, hL⟩ := CW.extend (∂Δ[n + 1]).ι (Z := Z) f.hom K h₀
  let f' : ambient (n + 1) ⟶ Z := TopCat.ofHom ⟨fun a ↦ L a 1, by fun_prop⟩
  have hl (j a) : (face j ≫ f') a = G j a 1 :=
    DFunLike.congr_fun ((hL (facet j a)).trans (hK j a)) 1
  refine ⟨f', ConcreteCategory.hom_ext _ _ fun a ↦ ?_, fun j hj ↦
    ConcreteCategory.hom_ext _ _ fun a ↦ ?_⟩
  · rw [hl]
    unfold G
    rw [ite_eq_left rfl]
    exact H.apply_one _
  · rw [hl]
    unfold G
    rw [ite_eq_right hj]
    rfl

/-- A zero difference allows replacing one face of a filler while
keeping all of its other faces unchanged. -/
theorem replace_face [Nontrivial (Fin (n + 1))]
    (x y : S Z _⦋n + 1⦌) (e : Matching x y) (z : Z)
    (hx : vertex x = z) (hy : vertex y = z) (hz : difference x y e z hx hy = 0)
    (u : S Z _⦋n + 2⦌) (i : Fin (n + 3)) (hi : (S Z).δ i u = y) :
    ∃ u' : S Z _⦋n + 2⦌, (S Z).δ i u' = x ∧ ∀ j, j ≠ i → (S Z).δ j u' = (S Z).δ j u := by
  have h := ((difference_eq_zero x y e z hx hy).mp hz).symm
  rw [← hi, realize_face] at h
  obtain ⟨f', hi', hj'⟩ := move_face (realize u) i (realize x) h.some
  refine ⟨simplex f', realize_injective ?_, fun j hj ↦ realize_injective ?_⟩
  · rw [realize_face, realize_simplex, hi']
  · rw [realize_face, realize_simplex, realize_face, hj' j hj]

end EtaleHomotopy.Singular
