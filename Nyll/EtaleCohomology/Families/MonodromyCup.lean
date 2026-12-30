/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FiniteMonodromy
public import Nyll.EtaleCohomology.Classical.FiniteLevelCup
import Nyll.EtaleCohomology.Families.FibreCup

/-!
# Monodromy commutes with cup by a global class

Only the right factor is assumed to extend to the total space. The
statement requires neither a trace trivialization nor an equivariant
choice of a lift of the left factor.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology Stacks.ConstantSheaf EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard subsingleton_point_group

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) {X T : Scheme.{u}}
    (g : X ⟶ Y.obj) [IsProper g] [Smooth g] (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤)))

/-- Equivariance of cup with a global class at every cyclic level. -/
theorem finiteMonodromy_cup {i j : ℕ} (r : ℕ)
    (σ : EtaleFundamentalGroup Y.obj (y.map b)) (z : finiteLevelCohomology T ℓ r i)
    (x : finiteLevelCohomology X ℓ r j) :
    finiteMonodromy B Y hΩ b y g h e sq hℓ (i + j) r σ
        (finiteLevelCup T ℓ r i j (i + j) rfl z (finiteLevelCohomologyPullback ℓ e r j x)) =
      finiteLevelCup T ℓ r i j (i + j) rfl (finiteMonodromy B Y hΩ b y g h e sq hℓ i r σ z)
        (finiteLevelCohomologyPullback ℓ e r j x) := by
  obtain ⟨a, ha⟩ := exists_fibre_cup_map g ℓ i r x
  let u (w : finiteLevelCohomology T ℓ r i) : finiteLevelCohomology T ℓ r (i + j) :=
    finiteLevelCup T ℓ r i j (i + j) rfl w (finiteLevelCohomologyPullback ℓ e r j x)
  have hu := ha b h e sq
  have hc := finiteMonodromy_map B Y hΩ b y g h e sq hℓ i
    (j := i + j) (r := r) (s := r) a u hu σ z
  dsimp only [u] at hc
  exact hc

end EtaleCohomology.Families
