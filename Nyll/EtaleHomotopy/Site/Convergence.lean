/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.StableTerms

/-!
# Convergence of first quadrant exact couples

On the diagonal of total degree `n`, column `p` is identified with
the `p`-th graded quotient of the target for every page number greater
than both `p` and `n-p+1`. In particular the whole diagonal stabilizes
by page `n+2`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

noncomputable section

namespace FirstQuadrant

variable {C : ExactCouple.{u} 1} (h : C.FirstQuadrant)

section

variable (n p t : ℕ) (ht : p ≤ t)

/-- The edge map descended to the associated graded group. -/
def gradedMap : C.graded n p →+ (C.iterate t).E (diagonal n p) :=
  QuotientAddGroup.lift _ (h.edge n p t ht)
    (fun a ha ↦ (h.edge_eq_zero n p t ht a).mpr ha)

theorem gradedMap_apply (a : C.filtration n p) :
    h.gradedMap n p t ht (QuotientAddGroup.mk a) = h.edge n p t ht a :=
  QuotientAddGroup.lift_mk' _ _ a

theorem gradedMap_injective : Function.Injective (h.gradedMap n p t ht) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [gradedMap_apply, edge_eq_zero] at ha
  exact (QuotientAddGroup.eq_zero_iff _).mpr ha

theorem gradedMap_surjective (hn : n < p + t) :
    Function.Surjective (h.gradedMap n p t ht) := by
  intro a
  obtain ⟨x, rfl⟩ := h.edge_surjective n p t ht hn a
  exact ⟨_, h.gradedMap_apply n p t ht x⟩

/-- Identification with the associated graded of the abutment in the
stable range. -/
def gradedEquiv (hn : n < p + t) :
    C.graded n p ≃+ (C.iterate t).E (diagonal n p) :=
  AddEquiv.ofBijective _ ⟨h.gradedMap_injective n p t ht, h.gradedMap_surjective n p t ht hn⟩

end

/-- Convergence of the actual spectral sequence at any bidegree of
the first quadrant. -/
def convergence (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    AddCommGrpCat.of (C.graded (p + q) p) ≅
      (C.spectralSequence.page r (by omega)).X (p, q) := by
  let k := (r - 1).toNat
  have hr : r = (k : ℤ) + 1 := by omega
  have he : diagonal (p + q) p = ((p : ℤ), (q : ℤ)) := by
    ext <;> simp only [diagonal, Nat.cast_add]
    omega
  refine (h.gradedEquiv (p + q) p k (by omega) (by omega)).toAddCommGrpIso ≪≫ ?_
  apply eqToIso
  have aux (s : ℤ) (hs : 1 ≤ s) (e : s = (k : ℤ) + 1) :
      (C.spectralSequence.page s hs).X (p, q) = (C.iterate k).E (diagonal (p + q) p) := by
    subst s
    rw [page_nat, he]
  rw [aux _ _ hr]

end FirstQuadrant

end

end ExactCouple

end EtaleHomotopy
