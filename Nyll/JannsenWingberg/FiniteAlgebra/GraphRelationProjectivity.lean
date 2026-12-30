/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Nyll.JannsenWingberg.FiniteAlgebra.GraphRelationQuotient

/-! # Projectivity of the residual kernel of a graph-relation quotient -/

public section

namespace JannsenWingberg

open scoped MonoidAlgebra

/-- If the scalar projection preserves the first summand of the graph-relation quotient,
its kernel is equivariantly the third summand. -/
theorem exists_graphRelationScalarKernelEquiv
    {R G S D J B : Type*} [CommRing R] [Group G]
    [AddCommGroup S] [Module R S] [AddCommGroup D] [Module R D]
    [AddCommGroup J] [Module R J] [AddCommGroup B] [Module R B]
    (ρ : Representation R G S) (δ : Representation R G D) (π : Representation R G J)
    (σ : Representation R G B) (f : (ρ.prod (δ.prod π)).IntertwiningMap σ)
    (hf : Function.Surjective f) (k : D →ₗ[R] J)
    (hGraph : ∀ s d z, f (s, d, z) = 0 ↔ s = 0 ∧ z = k d)
    (a : σ.IntertwiningMap ρ) (ha : ∀ s d z, a (f (s, d, z)) = s) :
    ∃ e : π.Equiv a.ker.toRepresentation,
      ∀ z : J, (e z).val = f (0, 0, z) := by
  obtain ⟨e, he⟩ := exists_graphRelationQuotientEquiv ρ δ π σ f hf k hGraph
  have he₀ (s : S) (z : J) : e (s, z) = f (s, 0, z) := by
    simpa only [map_zero, sub_zero] using he s (0 : D) z
  have hproj (s : S) (z : J) : a (e (s, z)) = s := (congrArg a (he₀ s z)).trans (ha s 0 z)
  let l : π.IntertwiningMap σ :=
    e.toIntertwiningMap.comp (Representation.IntertwiningMap.inr R ρ π)
  let i : π.IntertwiningMap a.ker.toRepresentation :=
    { toLinearMap := l.toLinearMap.codRestrict _ (fun z => hproj 0 z)
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact DFunLike.congr_fun (l.isIntertwining' g) z }
  have hi (z : J) : (i z).val = e (0, z) := rfl
  have hInj : Function.Injective i := by
    intro z z' h
    have hz := (hi z).symm.trans ((congrArg Subtype.val h).trans (hi z'))
    exact congrArg Prod.snd (e.injective hz)
  have hSurj : Function.Surjective i := by
    intro b
    obtain ⟨⟨s, z⟩, hb⟩ := e.surjective b.val
    have hs : s = 0 := (hproj s z).symm.trans ((congrArg a hb).trans b.property)
    refine ⟨z, Subtype.ext ?_⟩
    rw [hi, ← hs]
    exact hb
  exact ⟨i.ofBijective ⟨hInj, hSurj⟩, he₀ 0⟩

/-- The kernel of the scalar projection is projective whenever the third summand of the
graph-relation presentation is projective. -/
theorem projective_graphRelationScalarKernel
    {R G S D J B : Type*} [CommRing R] [Group G]
    [AddCommGroup S] [Module R S] [AddCommGroup D] [Module R D]
    [AddCommGroup J] [Module R J] [AddCommGroup B] [Module R B]
    (ρ : Representation R G S) (δ : Representation R G D) (π : Representation R G J)
    (σ : Representation R G B) (f : (ρ.prod (δ.prod π)).IntertwiningMap σ)
    (hf : Function.Surjective f) (k : D →ₗ[R] J)
    (hGraph : ∀ s d z, f (s, d, z) = 0 ↔ s = 0 ∧ z = k d)
    (a : σ.IntertwiningMap ρ) (ha : ∀ s d z, a (f (s, d, z)) = s)
    [Module.Projective R[G] π.asModule] :
    Module.Projective R[G] a.ker.toRepresentation.asModule := by
  obtain ⟨e, _⟩ := exists_graphRelationScalarKernelEquiv ρ δ π σ f hf k hGraph a ha
  let l := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective l e.bijective)

end JannsenWingberg
