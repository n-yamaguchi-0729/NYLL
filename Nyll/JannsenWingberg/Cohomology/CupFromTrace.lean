/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.HeisenbergCup

/-!
# A nonzero cup product detected on the relator trace
-/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP

namespace Heisenberg

variable {R G : Type*} [CommRing R] [Group G] [TopologicalSpace G]
variable {half : R} [TopologicalSpace (Heisenberg half)] [DiscreteTopology (Heisenberg half)]
variable [TopologicalSpace (Multiplicative R)]

/-- Two continuous determinant lifts with the same vector coordinates differ by a central
character. Its value on any element killed by the second lift is the first lift's central
coordinate. -/
theorem exists_centralCharacter_of_same_faces (θ₁ θ₂ : G →ₜ* Heisenberg half)
    (hfirst : ∀ x, (θ₁ x).first = (θ₂ x).first)
    (hsecond : ∀ x, (θ₁ x).second = (θ₂ x).second) :
    ∃ c : G →ₜ* Multiplicative R,
      (∀ x, (c x).toAdd = (θ₁ x).central - (θ₂ x).central) ∧
      ∀ x, θ₁ x = centralInclusion (c x) * θ₂ x := by
  let c : G →ₜ* Multiplicative R :=
    { toFun := fun x => Multiplicative.ofAdd ((θ₁ x).central - (θ₂ x).central)
      map_one' := by
        rw [map_one, map_one]
        change Multiplicative.ofAdd ((0 : R) - 0) = Multiplicative.ofAdd 0
        rw [sub_zero]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        change (θ₁ (x * y)).central - (θ₂ (x * y)).central =
          (θ₁ x).central - (θ₂ x).central + ((θ₁ y).central - (θ₂ y).central)
        rw [map_mul, map_mul]
        simp only [central_mul, hfirst, hsecond]
        ring
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun z : Heisenberg half × Heisenberg half =>
          Multiplicative.ofAdd (z.1.central - z.2.central))).comp
          (θ₁.continuous_toFun.prodMk θ₂.continuous_toFun) }
  refine ⟨c, fun _ => rfl, ?_⟩
  intro x
  apply Heisenberg.ext
  · change (θ₁ x).first = 0 + (θ₂ x).first
    rw [hfirst, zero_add]
  · change (θ₁ x).second = 0 + (θ₂ x).second
    rw [hsecond, zero_add]
  · change (θ₁ x).central = (θ₁ x).central - (θ₂ x).central + (θ₂ x).central +
      half * (0 * (θ₂ x).second - 0 * (θ₂ x).first)
    ring

end Heisenberg

variable {p : ℕ} [Fact p.Prime]
variable {U Z ι : Type*} [Group U] [TopologicalSpace U]
variable [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z]
variable {half : ZMod p} [TopologicalSpace (Heisenberg half)] [DiscreteTopology (Heisenberg half)]

/-- A nonzero determinant trace on a family of kernel elements detects a nonzero cup when
all ambient characters have zero trace on that family. -/
theorem continuousH1CupClassLifted_ne_zero_of_heisenbergTrace
    (hhalf : half + half = 1) (q : U →ₜ* Z)
    (r : ι → q.toMonoidHom.ker) (trace : (ι → ZMod p) → ZMod p)
    (htrace : ∀ c : U →ₜ* Multiplicative (ZMod p), trace (fun t => (c (r t).val).toAdd) = 0)
    (a b : ContinuousH1ZMod (p := p) (G := Z))
    (θ : U →ₜ* Heisenberg half)
    (hfirst : ∀ u, (θ u).first = a (Additive.ofMul (q u)))
    (hsecond : ∀ u, (θ u).second = b (Additive.ofMul (q u)))
    (hnonzero : trace (fun t => (θ (r t).val).central) ≠ 0) :
    continuousH1CupClassLifted a b ≠ 0 := by
  intro hz
  obtain ⟨s, hs₁, hs₂⟩ := (exists_heisenbergLift_iff_cup_eq_zero hhalf a b).mpr hz
  have hfaces₁ (u : U) : (θ u).first = ((s.comp q) u).first :=
    (hfirst u).trans (hs₁ (q u)).symm
  have hfaces₂ (u : U) : (θ u).second = ((s.comp q) u).second :=
    (hsecond u).trans (hs₂ (q u)).symm
  obtain ⟨c, hc, _⟩ := Heisenberg.exists_centralCharacter_of_same_faces θ (s.comp q) hfaces₁ hfaces₂
  have hvals (t : ι) : (c (r t).val).toAdd = (θ (r t).val).central := by
    rw [hc]
    have hqr : q (r t).val = 1 := MonoidHom.mem_ker.mp (r t).property
    change (θ (r t).val).central - (s (q (r t).val)).central = _
    rw [hqr, map_one]
    exact sub_zero _
  exact hnonzero ((congrArg trace (funext hvals)).symm.trans (htrace c))

end JannsenWingberg
