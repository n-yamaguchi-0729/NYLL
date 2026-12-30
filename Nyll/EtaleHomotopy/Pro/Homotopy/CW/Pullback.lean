/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Rectangle
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.PathMatch

/-!
# Gluing and path components of a mapping space

Use just the pullback properties on points and compatible paths.
Objectwise homotopy equivalences of the three pieces then induce a
bijection of path components, provided the first restriction maps
have path lifting and adjustment.
-/

@[expose] public section

noncomputable section

open ContinuousMap

namespace EtaleHomotopy.CW

variable {A B D P A' B' D' P' : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace A'] [TopologicalSpace B']
  [TopologicalSpace D'] [TopologicalSpace P']

/-- Mapping out of a pushout gives a pullback on points and paths. -/
structure MappingSquare (t : C(B, A)) (l : C(D, A)) (r : C(P, B)) (b : C(P, D)) : Prop where
  /-- Commutativity. -/
  comm : ∀ p, t (r p) = l (b p)
  /-- Compatible maps glue. -/
  glue : ∀ x y, t x = l y → ∃ p, r p = x ∧ b p = y
  /-- Compatible paths of maps glue. -/
  paths : ∀ p q, ∀ H : Path (r p) (r q), ∀ K : Path (b p) (b q),
    (∀ s, t (H s) = l (K s)) → Nonempty (Path p q)
  /-- Restriction to the attaching subspace has both lifting properties. -/
  lifts : LiftsPaths t

variable {t : C(B, A)} {l : C(D, A)} {r : C(P, B)} {b : C(P, D)}
  {t' : C(B', A')} {l' : C(D', A')} {r' : C(P', B')} {b' : C(P', D')}
  {a : C(A', A)} {c : C(B', B)} {d : C(D', D)} {e : C(P', P)}
  (s : MappingSquare t l r b) (s' : MappingSquare t' l' r' b')
  (ha : EquivMap a) (hc : EquivMap c) (hd : EquivMap d)
  (ht : ∀ x, t (c x) = a (t' x)) (hl : ∀ x, l (d x) = a (l' x))
  (hr : ∀ x, r (e x) = c (r' x)) (hb : ∀ x, b (e x) = d (b' x))

include s s' ha hc hd ht hl hr hb

/-- Surjectivity on path components after gluing. -/
theorem MappingSquare.surjective (x : P) : ∃ y : P', Nonempty (Path x (e y)) := by
  obtain ⟨y, ⟨K⟩⟩ := hd.exists_path (b x)
  let H := (K.map l.continuous).cast (s.comm x) (hl y).symm
  obtain ⟨z, hz, Q, hQ⟩ := rectangle s.lifts s'.lifts hc ha ht (r x) (l' y) H
  obtain ⟨p, hp, hp'⟩ := s'.glue z y hz
  have he : r (e p) = c z := (hr p).trans (congrArg c hp)
  have he' : b (e p) = d y := (hb p).trans (congrArg d hp')
  exact ⟨p, s.paths x (e p) (Q.cast rfl he) (K.cast rfl he') hQ⟩

/-- Injectivity on path components after gluing. -/
theorem MappingSquare.injective (x y : P') (H : Path (e x) (e y)) :
    Nonempty (Path x y) := by
  obtain ⟨Q, hQ⟩ := hc.matching_path (H.map r.continuous) (hr x) (hr y)
  obtain ⟨K, hK⟩ := hd.matching_path (H.map b.continuous) (hb x) (hb y)
  have h : PathMatch (Q.map t'.continuous) (K.map l'.continuous) := by
    apply PathMatch.reflect ha (s'.comm x) (s'.comm y)
    refine PathMatch.trans ?_ ((hQ.map t).trans ?_)
    · exact PathMatch.of_pointwise (fun u ↦ (ht (Q u)).symm)
    · refine PathMatch.trans ?_ ((hK.map l).symm.trans ?_)
      · exact PathMatch.of_pointwise (fun u ↦ s.comm (H u))
      · exact PathMatch.of_pointwise (fun u ↦ hl (K u))
  obtain ⟨Q', hQ'⟩ := s'.lifts.adjust Q _ (h.cast (s'.comm x) (s'.comm y))
  exact s'.paths x y Q' K fun u ↦ congrArg
    (fun w : Path (t' (r' x)) (t' (r' y)) ↦ w u) hQ'

end EtaleHomotopy.CW
