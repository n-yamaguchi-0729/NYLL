/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SpectralSequenceMap
public import Nyll.EtaleHomotopy.Site.Convergence

/-!
# The induced morphism on the filtered abutment

The internal maps of a morphism of couples preserve the filtration
of each target group. They induce maps on all graded pieces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

namespace Hom

open HomologicalComplex

noncomputable section

variable {C C' : ExactCouple.{u} 1} (f : Hom C C')

/-- The morphism on abutments. -/
abbrev targetMap (n : ℕ) : C.target n →+ C'.target n := f.D (diagonal n 0)

theorem comm_toTarget (n p : ℕ) (a : C.D (diagonal n p)) :
    f.targetMap n (C.toTarget n p a) = C'.toTarget n p (f.D _ a) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [toTarget, toTarget, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ih, f.comm_i]

theorem targetMap_mem (n p : ℕ) {a : C.target n} (ha : a ∈ C.filtration n p) :
    f.targetMap n a ∈ C'.filtration n p := by
  obtain ⟨a, rfl⟩ := ha
  exact ⟨_, (f.comm_toTarget n p a).symm⟩

/-- The restriction of a map of the targets to the subgroups of the filtration. -/
def filtrationMap (n p : ℕ) : C.filtration n p →+ C'.filtration n p :=
  ((f.targetMap n).comp (C.filtration n p).subtype).codRestrict _
    (fun a ↦ f.targetMap_mem n p a.property)

theorem filtrationMap_toTarget (n p : ℕ) (a : C.D (diagonal n p)) :
    f.filtrationMap n p ((C.toTarget n p).rangeRestrict a) =
      (C'.toTarget n p).rangeRestrict (f.D _ a) :=
  Subtype.ext (f.comm_toTarget n p a)

/-- The morphism between graded pieces of the abutments. -/
def gradedMap (n p : ℕ) : C.graded n p →+ C'.graded n p :=
  QuotientAddGroup.map _ _ (f.filtrationMap n p)
    (fun a ha ↦ f.targetMap_mem n (p + 1) (a := a.val) ha)

theorem gradedMap_mk (n p : ℕ) (a : C.filtration n p) :
    f.gradedMap n p (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (f.filtrationMap n p a) := rfl

/-- Compatibility of an iterated map of exact couples with the internal surjections. -/
theorem comm_internal (t : ℕ) (x : Grade) (a : C.D x) :
    (f.iterate t).D x (C.internal t x a) = C'.internal t x (f.D x a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ((f.iterate t).derivedD_toDerivedD (C.internal t x a)).trans
      (congrArg ((C'.iterate t).toDerivedD x) ih)

/-- Naturality of the map from the filtration to the stable terms. -/
theorem comm_edge (h : C.FirstQuadrant) (h' : C'.FirstQuadrant)
    (n p t : ℕ) (ht : p ≤ t) (a : C.filtration n p) :
    (f.iterate t).E _ (h.edge n p t ht a) =
      h'.edge n p t ht (f.filtrationMap n p a) := by
  obtain ⟨a, rfl⟩ := (C.toTarget n p).rangeRestrict_surjective a
  rw [filtrationMap_toTarget, h.edge_apply, h'.edge_apply, comm_j, comm_internal]

/-- Naturality of the stable quotient map. -/
theorem comm_gradedMap (h : C.FirstQuadrant) (h' : C'.FirstQuadrant)
    (n p t : ℕ) (ht : p ≤ t) (a : C.graded n p) :
    (f.iterate t).E _ (h.gradedMap n p t ht a) =
      h'.gradedMap n p t ht (f.gradedMap n p a) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [gradedMap_mk, h.gradedMap_apply, h'.gradedMap_apply, comm_edge]

end

end Hom

end ExactCouple

end EtaleHomotopy
