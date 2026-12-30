/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Homotopy

/-!
# Transport of differences in the higher homotopy local system

The two change-of-marking formulas are stated directly as identities
in the coefficient fibers for use in obstruction cochains.
-/

@[expose] public section

noncomputable section

open CategoryTheory FundamentalGroupoid

universe u

namespace EtaleHomotopy.Difference

open Cell

variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)] {Z : TopCat.{u}}
  {g h g' h' : ambient n ⟶ Z} {e : inclusion n ≫ g = inclusion n ≫ h}
  {e' : inclusion n ≫ g' = inclusion n ≫ h'}

/-- A simultaneous homotopy transports the difference along the
path of the chosen point. -/
theorem diff_homotopy (a : shell n) {z z' : Z}
    {hg : g (inclusion n a) = z} {hh : h (inclusion n a) = z}
    {hg' : g' (inclusion n a) = z'} {hh' : h' (inclusion n a) = z'}
    (H : g.hom.Homotopy g'.hom) (K : h.hom.Homotopy h'.hom)
    (w : ∀ t b, H (t, inclusion n b) = K (t, inclusion n b))
    (r : Path z z') (hr : ∀ t, r t = H (t, inclusion n a)) :
    (Higher.localSystem n Z).map (fromPath (Path.Homotopic.Quotient.mk r))
      (diff a g h e z hg hh) = diff a g' h' e' z' hg' hh' :=
  act_diff_homotopy a H K w r hr

/-- Transport between two markings on the same pair of fillings. -/
theorem diff_change_vertex (a b : shell n) {z z' : Z}
    {hg : g (inclusion n a) = z} {hh : h (inclusion n a) = z}
    {hg' : g (inclusion n b) = z'} {hh' : h (inclusion n b) = z'}
    (p : Path (inclusion n a) (inclusion n b))
    (r : Path z z') (hr : ∀ t, r t = g (p t)) :
    (Higher.localSystem n Z).map (fromPath (Path.Homotopic.Quotient.mk r))
      (diff a g h e z hg hh) = diff b g h e z' hg' hh' :=
  act_diff_change_vertex a b p r hr

end EtaleHomotopy.Difference
