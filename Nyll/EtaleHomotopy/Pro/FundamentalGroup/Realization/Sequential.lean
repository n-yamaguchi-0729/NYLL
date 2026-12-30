/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Diagram

/-!
# Coproducts and sequences of comparisons

For a sequence of comparisons, extend the chosen lifts inductively.
Monomorphisms on the target sequence allow corrections on the preceding
terms by relative lifting, so the resulting lifts agree strictly.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.EdgeCocycle.Comparison

variable {G : Type u} [Group G]

/-- A coproduct of comparisons is a comparison. -/
theorem of_discrete {I : Type u} {F F' : Discrete I ⥤ SSet.{u}}
    {s : Cocone F} {s' : Cocone F'} (hs : IsColimit s)
    (hs' : IsColimit s') (φ : F ⟶ F') (q : s.pt ⟶ s'.pt)
    (w : ∀ i, s.ι.app i ≫ q = φ.app i ≫ s'.ι.app i)
    (h : ∀ i, Comparison G (φ.app i)) : Comparison G q := by
  refine of_colimit hs hs' φ q w h ?_
  intro c
  have hi : ∀ i, Nonempty (Lift (s := s) φ c i) := by
    intro i
    obtain ⟨d, a, ha⟩ := (h i).lift (c.pullback (s.ι.app i))
    exact ⟨⟨d, a, ha⟩⟩
  refine ⟨fun i ↦ (hi i).some, ?_⟩
  rintro ⟨i⟩ ⟨j⟩ f
  have e : i = j := Discrete.eq_of_hom f
  subst j
  rw [Subsingleton.elim f (𝟙 _), F.map_id, F'.map_id]
  exact ⟨rfl, rfl⟩

variable {F F' : ℕ ⥤ SSet.{u}} {s : Cocone F} {s' : Cocone F'}

/-- Successive inclusions in the target allow us to make the lifts compatible. -/
theorem of_sequential (hs : IsColimit s) (hs' : IsColimit s')
    (φ : F ⟶ F') (q : s.pt ⟶ s'.pt)
    (w : ∀ i, s.ι.app i ≫ q = φ.app i ≫ s'.ι.app i)
    (h : ∀ i, Comparison G (φ.app i))
    (hm : ∀ i, Mono (F'.map (homOfLE (Nat.le_succ i)))) : Comparison G q := by
  refine of_colimit hs hs' φ q w h ?_
  intro c
  let T (n : ℕ) := Lift (s := s) φ c n
  let R {i j : ℕ} (f : i ⟶ j) (x : T i) (y : T j) :=
    y.d.pullback (F'.map f) = x.d ∧ restrictLabel 0 (F.map f) y.a = x.a
  have step : ∀ n, ∀ x : T n, ∃ y : T (n + 1), R (homOfLE (Nat.le_succ n)) x y := by
    intro n x
    let f := homOfLE (Nat.le_succ n)
    have : Mono (F'.map f) := hm n
    obtain ⟨d, a, ha, hd, ea⟩ := (h n).relative (h (n + 1)) (φ.naturality f)
      (c.pullback (s.ι.app (n + 1))) x.d x.a (by
        rw [← pullback_comp, s.w]
        exact x.intertwines)
    exact ⟨⟨d, a, ha⟩, hd, ea⟩
  choose next hn using step
  obtain ⟨d, a, ha⟩ := (h 0).lift (c.pullback (s.ι.app 0))
  let L : ∀ n, T n := Nat.rec (motive := T) ⟨d, a, ha⟩ next
  refine ⟨L, ?_⟩
  intro i j f
  change R f (L i) (L j)
  have hle := leOfHom f
  revert f
  induction j, hle using Nat.le_induction with
  | base =>
    intro f
    unfold R
    rw [Subsingleton.elim f (𝟙 _), F.map_id, F'.map_id]
    exact ⟨rfl, rfl⟩
  | succ j hj ih =>
    intro f
    let g := homOfLE hj
    let k := homOfLE (Nat.le_succ j)
    obtain ⟨e, p⟩ := ih g
    have hstep : R k (L j) (L (j + 1)) := hn j (L j)
    unfold R
    rw [Subsingleton.elim f (g ≫ k), F'.map_comp, F.map_comp, pullback_comp, hstep.1, e]
    exact ⟨rfl, (congrArg (restrictLabel 0 (F.map g)) hstep.2).trans p⟩

end EtaleHomotopy.EdgeCocycle.Comparison
