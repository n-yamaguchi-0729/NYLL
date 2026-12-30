/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.AbutmentFiltration

/-!
# Stable page terms as quotients of the filtration

The horizontal map factors through the subgroup of the abutment
once the incoming source is beyond the vertical axis. It becomes
surjective when the outgoing target is below the horizontal axis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

noncomputable section

namespace FirstQuadrant

variable {C : ExactCouple.{u} 1} (h : C.FirstQuadrant)
  (n p t : ℕ) (ht : p ≤ t)

include h ht in
theorem internal_vanish (a : C.D (diagonal n p))
    (ha : (C.toTarget n p).rangeRestrict a = 0) :
    ((C.iterate t).j (diagonal n p)).comp (C.internal t _) a = 0 := by
  have hz : C.toTarget n p a = 0 := congrArg Subtype.val ha
  rw [AddMonoidHom.comp_apply, (h.internal_zero_iff n p t ht _).mpr hz, map_zero]

/-- The map from a filtration subgroup to the corresponding term on
the page after `t` derivations. -/
def edge : C.filtration n p →+ (C.iterate t).E (diagonal n p) :=
  descend _ (C.toTarget n p).rangeRestrict_surjective _ (h.internal_vanish n p t ht)

theorem edge_apply (a : C.D (diagonal n p)) :
    h.edge n p t ht ((C.toTarget n p).rangeRestrict a) =
      (C.iterate t).j _ (C.internal t _ a) :=
  descend_apply _ (C.toTarget n p).rangeRestrict_surjective _ (h.internal_vanish n p t ht) a

theorem edge_eq_zero (a : C.filtration n p) :
    h.edge n p t ht a = 0 ↔ a ∈ C.nextTerm n p := by
  obtain ⟨x, rfl⟩ := (C.toTarget n p).rangeRestrict_surjective a
  rw [edge_apply, (C.iterate t).ij (lower_diagonal n p)]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := C.internal_surjective t _ b
    rw [internal_i] at hb
    have hz : C.internal t _ (C.i (lower_diagonal n p) y - x) = 0 := by
      rw [map_sub, hb, sub_self]
    have he := (h.internal_zero_iff n p t ht _).mp hz
    rw [map_sub, sub_eq_zero] at he
    exact ⟨y, he⟩
  · rintro ⟨y, hy⟩
    change C.toTarget n p (C.i (lower_diagonal n p) y) = C.toTarget n p x at hy
    refine ⟨C.internal t _ y, ?_⟩
    rw [internal_i, ← sub_eq_zero, ← map_sub, internal_zero_iff h n p t ht,
      map_sub, hy, sub_self]

theorem edge_surjective (hn : n < p + t) : Function.Surjective (h.edge n p t ht) := by
  intro a
  let y := next ((t : ℤ) + 1) (diagonal n p)
  have := (h.iterate t).D y (by
    simp only [y, next, diagonal, Prod.snd_add]
    omega)
  have he : (C.iterate t).k (y := y) rfl a = 0 := Subsingleton.elim _ _
  obtain ⟨b, rfl⟩ := ((C.iterate t).jk rfl a).mp he
  obtain ⟨x, rfl⟩ := C.internal_surjective t _ b
  exact ⟨_, h.edge_apply n p t ht x⟩

end FirstQuadrant

end

end ExactCouple

end EtaleHomotopy
