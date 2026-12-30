/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Equivariance detected after a surjective intertwining map

The calculated scalar projection of the actual second layer can be made
equivariant from its composite with the surjective power-and-commutator map.
-/

@[expose] public section

namespace JannsenWingberg

universe uA uΓ uU uV uW

variable {A : Type uA} {Γ : Type uΓ} {U : Type uU} {V : Type uV} {W : Type uW}
  [Semiring A] [Monoid Γ] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
  [Module A U] [Module A V] [Module A W]
  (ρ : Representation A Γ U) (σ : Representation A Γ V) (τ : Representation A Γ W)

/-- A specified linear factor of two intertwining maps is equivariant when the first map
is surjective. The underlying linear map and all of its existing calculations are retained. -/
def intertwiningMap_of_surjective_comp
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q)
    (r : ρ.IntertwiningMap τ) (a : V →ₗ[A] W)
    (ha : a.comp q.toLinearMap = r.toLinearMap) : σ.IntertwiningMap τ :=
  a.intertwiningMap_of_isIntertwiningMap σ τ (by
    intro γ v
    obtain ⟨u, rfl⟩ := hq v
    have heval (z : U) : a (q z) = r z := DFunLike.congr_fun ha z
    calc
      a (σ γ (q u)) = a (q (ρ γ u)) :=
        congrArg a (Representation.IntertwiningMap.isIntertwining ρ σ q γ u).symm
      _ = r (ρ γ u) := heval (ρ γ u)
      _ = τ γ (r u) := Representation.IntertwiningMap.isIntertwining ρ τ r γ u
      _ = τ γ (a (q u)) := congrArg (τ γ) (heval u).symm)

/-- Descending equivariance does not change the supplied linear map. -/
theorem intertwiningMap_of_surjective_comp_toLinearMap
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q)
    (r : ρ.IntertwiningMap τ) (a : V →ₗ[A] W)
    (ha : a.comp q.toLinearMap = r.toLinearMap) :
    (intertwiningMap_of_surjective_comp ρ σ τ q hq r a ha).toLinearMap = a := rfl

end JannsenWingberg
