/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining

/-! # Equivariant elimination of a graph relation -/

public section

namespace JannsenWingberg

/-- An equivariant quotient whose kernel is the graph over one summand retains the other
two summands. The eliminated coordinate contributes to the third summand with a minus sign. -/
theorem exists_graphRelationQuotientEquiv
    {R G S D J B : Type*} [CommRing R] [Monoid G]
    [AddCommGroup S] [Module R S] [AddCommGroup D] [Module R D]
    [AddCommGroup J] [Module R J] [AddCommGroup B] [Module R B]
    (ρ : Representation R G S) (δ : Representation R G D) (π : Representation R G J)
    (σ : Representation R G B) (f : (ρ.prod (δ.prod π)).IntertwiningMap σ)
    (hf : Function.Surjective f) (k : D →ₗ[R] J)
    (hGraph : ∀ s d z, f (s, d, z) = 0 ↔ s = 0 ∧ z = k d) :
    ∃ e : (ρ.prod π).Equiv σ, ∀ s d z, e (s, z - k d) = f (s, d, z) := by
  let i : (ρ.prod π).IntertwiningMap (ρ.prod (δ.prod π)) :=
    (Representation.IntertwiningMap.fst R ρ π).prod
      ((0 : (ρ.prod π).IntertwiningMap δ).prod (Representation.IntertwiningMap.snd R ρ π))
  let l := f.comp i
  have hFormula (s : S) (d : D) (z : J) : l (s, z - k d) = f (s, d, z) := by
    have hk : f (0, d, k d) = 0 := (hGraph 0 d (k d)).mpr ⟨rfl, rfl⟩
    change f (s, 0, z - k d) = f (s, d, z)
    have hz : ((s, d, z) : S × D × J) - (0, d, k d) = (s, 0, z - k d) := by
      apply Prod.ext
      · exact sub_zero s
      · exact Prod.ext (sub_self d) rfl
    rw [← hz, map_sub, hk, sub_zero]
  have hInjective : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    rintro ⟨s, z⟩ hz
    change f (s, 0, z) = 0 at hz
    obtain ⟨hs, hz⟩ := (hGraph s 0 z).mp hz
    exact Prod.ext hs (hz.trans (map_zero k))
  have hSurjective : Function.Surjective l := by
    intro b
    obtain ⟨⟨s, d, z⟩, hb⟩ := hf b
    exact ⟨(s, z - k d), (hFormula s d z).trans hb⟩
  exact ⟨l.ofBijective ⟨hInjective, hSurjective⟩, hFormula⟩

end JannsenWingberg
