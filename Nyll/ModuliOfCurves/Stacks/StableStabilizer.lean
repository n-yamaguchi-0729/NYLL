/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.PointedDerivations
public import Nyll.ModuliOfCurves.Stacks.PointedStabilizer

/-!
# Infinitesimal rigidity of the smooth pointed moduli stack

This is the kernel calculation on the isomorphism presheaf itself.
It uses neither a presentation of the moduli stack nor its algebraicity.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack Infinitesimal

universe u

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ)
  {k : Type u} [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
  (hD : B.Contains (Spec (dual (.of k))))

/-- In the full stable range, two automorphisms of a geometric fiber after
extension to the dual numbers agree if they agree on reduction. -/
theorem Mgn_injective_reduction (h : 2 < 2 * g + n)
    (x : (Mgn B hZ g n).val.p.Fiber (integerSiteObject B hZ hk)) :
    Function.Injective ((isomSpace B integerBase hZ (Mgn B hZ g n)
      (integerSiteObject B hZ hk) x x).map (reduction hk hD).op) := by
  by_contra hn
  obtain ⟨X, p, hp, hs, hc, hg, D, hD', s, hi, hfix⟩ :=
    Mgn_exists_derivation_of_noninjective B hZ g n hk hD x hn
  have hb := two_mul_genus_add_le_two p D hD' s hi hfix
  rw [hg] at hb
  exact h.not_ge hb

end Nyll.ModuliOfCurves
