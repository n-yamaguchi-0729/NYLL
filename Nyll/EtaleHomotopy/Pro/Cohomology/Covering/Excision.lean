/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Slice

/-!
# Excision with coverings and comparison of squares

A map from a simplicial pushout to a square satisfying excision over
all coverings induces an integral equivalence on the unions whenever
the other three maps are integral equivalences. The reverse implication
lets us establish excision from an auxiliary pushout of small simplices.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.CartesianCover

open Excision

private theorem map_eq {Q Z : SSet.{u}} (p : Q ⟶ Z) {U V W T : Over Z}
    (a : U ⟶ V) (b : V ⟶ T) (c : U ⟶ W) (d : W ⟶ T)
    (h : a.left ≫ b.left = c.left ≫ d.left) :
    (baseChange p).map a ≫ (baseChange p).map b =
      (baseChange p).map c ≫ (baseChange p).map d := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (baseChange p).congr_map (Over.OverMorphism.ext h)

variable {A B D P A' B' D' P' : SSet.{u}}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {t' : A' ⟶ B'} {l' : A' ⟶ D'} {r' : B' ⟶ P'} {b' : D' ⟶ P'}
  [Mono t] [Mono t'] (sq : IsPushout t l r b) (sq' : CommSq t' l' r' b')
  (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : P ⟶ P')
  (ht : f ≫ t' = t ≫ g) (hl : f ≫ l' = l ≫ h)
  (hr : g ≫ r' = r ≫ k) (hb : h ≫ b' = b ≫ k)
  (hf : IntegralEquivalence f) (hg : IntegralEquivalence g) (hh : IntegralEquivalence h)

include sq ht hl hr hb hf hg hh

private theorem slice_iff {Q Z : SSet.{u}} {p : Q ⟶ Z} (hp : CartesianCover p) (u : P' ⟶ Z) :
    QuasiIso (integralChains.map ((baseChange p).map (overMap k (k ≫ u) u rfl))) ↔
      IntegralExcision ((overSquare sq' u).map (baseChange p)) := by
  let α := overMap f (t ≫ r ≫ k ≫ u) (t' ≫ r' ≫ u) (by
    rw [← Category.assoc, ht, Category.assoc, ← Category.assoc g, hr, Category.assoc])
  let β := overMap g (r ≫ k ≫ u) (r' ≫ u) (by rw [← Category.assoc, hr, Category.assoc])
  let γ := overMap h (b ≫ k ≫ u) (b' ≫ u) (by rw [← Category.assoc, hb, Category.assoc])
  let δ := overMap k (k ≫ u) u rfl
  have := preserves_colimits p WalkingSpan
  have := mono_baseChange p t _ (r ≫ k ≫ u) rfl
  have := mono_baseChange p t' _ (r' ≫ u) rfl
  exact quasiIso_iff_integralExcision ((overPushout sq (k ≫ u)).map (baseChange p))
    ((overSquare sq' u).map (baseChange p)) ((baseChange p).map α) ((baseChange p).map β)
    ((baseChange p).map γ) ((baseChange p).map δ)
    (map_eq p _ _ _ _ ht) (map_eq p _ _ _ _ hl)
    (map_eq p _ _ _ _ hr) (map_eq p _ _ _ _ hb)
    (IntegralEquivalence.baseChange_map hp α hf) (IntegralEquivalence.baseChange_map hp β hg)
    (IntegralEquivalence.baseChange_map hp γ hh)

/-- Transfer the integral equivalence through a pushout when the new square
satisfies excision over every covering, and conversely. -/
theorem equivalence_iff_excision : IntegralEquivalence k ↔ CoverExcision sq' := by
  constructor
  · intro hk Q Z p hp u
    exact (slice_iff sq sq' f g h k ht hl hr hb hf hg hh hp u).mp
      (IntegralEquivalence.baseChange_map hp _ hk)
  · intro hu
    apply IntegralEquivalence.of_slice
    intro Q p hp
    exact (slice_iff sq sq' f g h k ht hl hr hb hf hg hh hp (𝟙 P')).mpr (hu hp _)

end EtaleHomotopy.CartesianCover
