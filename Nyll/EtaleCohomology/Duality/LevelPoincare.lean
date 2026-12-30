/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteCupComparison
public import Nyll.EtaleCohomology.Duality.Poincare
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelPoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof

/-!
# Cup duality with cyclic coefficients on a smooth proper scheme

The power-level theorem is applied to the unit sheaf. In top degree it
gives a cyclic group and in complementary degrees it separates the first
argument of NYLL's ordinary finite cup product.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]

include hℓ p d

/-- The Yoneda duality statement for each prime power and the actual
constant coefficient sheaf. -/
theorem isDualityPerfect_of_smooth_proper (r : ℕ)
    (t : Ext.{u + 1} (unitAtLevel X ℓ r) (unitAtLevel X ℓ r) (2 * d) →+
      ZMod (ℓ ^ (r + 1))) (ht : Function.Injective t) :
    Ext.IsDualityPerfect (unitAtLevel X ℓ r) (unitAtLevel X ℓ r) (2 * d) t
      (unitAtLevel X ℓ r) := by
  have : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  apply isDualityPerfect_levelPow_of_isFiniteTypeLocallyConstant ℓ hℓ
    (fun h _ => poincareDualityCore h) (topCohomologyPointClass ℓ k hℓ) p d
    (nonempty_ext_unitSheaf_top_addEquiv_zmod_pow ℓ hℓ p d) r t ht
  exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ _
    (by rw [ModuleCat.isFG_iff]; exact Module.Finite.of_finite)

/-- The actual finite cup separates classes in complementary degrees,
even when the integral cohomology has torsion. -/
theorem finiteLevelCup_eq_zero_left_of_smooth_proper (r a b : ℕ) (h : a + b = 2 * d)
    (x : finiteLevelCohomology X ℓ r a) (hx : ∀ y, finiteLevelCup X ℓ r a b (2 * d) h x y = 0) :
    x = 0 := by
  obtain ⟨e⟩ := nonempty_ext_unitSheaf_top_addEquiv_zmod_pow ℓ hℓ p d r
  exact finiteLevelCup_eq_zero_left_of_duality X ℓ r h
    (isDualityPerfect_of_smooth_proper hℓ p d r e.toAddMonoidHom e.injective) x hx

end EtaleCohomology.Duality
