/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Criterion
public import Nyll.EtaleCohomology.KPiOne.FiniteConstant
public import Nyll.EtaleCohomology.KPiOne.Trivialization

/-!
# Achinger's theorem on affine schemes in positive characteristic

First pass to a connected finite étale cover on which the coefficients
are constant. A second finite étale cover kills the restricted class.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry.EtaleKPiOne

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsAffine X] [ConnectedSpace X] {p : ℕ}

/-- A connected affine scheme on which a prime vanishes is an étale `K(π,1)`. -/
theorem isEtaleKPiOne_of_prime_eq_zero (hp : p.Prime) (hp0 : (p : Γ(X, ⊤)) = 0) :
    X.IsEtaleKPiOne := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro F hF q hq x
  obtain ⟨U, a, hc, hf, he, hs, M, hM, ⟨e⟩⟩ := exists_connected_trivialization F hF
  have : IsAffine U := isAffine_of_isAffineHom a
  have hpU : (p : Γ(U, ⊤)) = 0 := by rw [← map_natCast a.appTop.hom, hp0, map_zero]
  exact KilledByFiniteEtale.of_restriction a
    (killsFiniteConstants_affine U hp hpU M _ e q hq _)

/-- **Achinger, Theorem 1.1.** Every connected affine `𝔽_p`-scheme is an étale
`K(π,1)` scheme. Here `f` is its structure morphism to `Spec 𝔽_p`. -/
theorem isEtaleKPiOne_of_affine_over_zmod (hp : p.Prime)
    (f : X ⟶ Spec (.of (ULift.{u} (ZMod p)))) : X.IsEtaleKPiOne := by
  apply X.isEtaleKPiOne_of_prime_eq_zero hp
  let g := ((ΓSpecIso _).inv ≫ f.appTop).hom
  rw [← map_natCast g, CharP.cast_eq_zero (ULift.{u} (ZMod p)) p, map_zero]

end AlgebraicGeometry.Scheme
