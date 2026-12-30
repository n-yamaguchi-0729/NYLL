/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeNaturality

/-!
# Two refinements annihilating a relative cohomology class

First annihilate the image of the class in absolute cohomology. By
exactness it then comes from the cohomology of the subspace. As soon as
this new class extends to the ambient space after a further refinement,
the original relative class vanishes there.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X A' X' A'' X'' : SSet.{u}} (L : LocalSystem X Ab.{u})
  {i : A ⟶ X} {i' : A' ⟶ X'} {i'' : A'' ⟶ X''}
  {a : A' ⟶ A} {b : X' ⟶ X} {a' : A'' ⟶ A'} {b' : X'' ⟶ X'}
  (s : CommSq a i' i b) {n : ℕ}

/-- After annihilating its absolute image, a relative class admits a boundary preimage. -/
theorem exists_relativeδ_of_pullCohomology_eq_zero [Mono i']
    (x : L.relativeCohomology i (n + 1))
    (hx : L.pullCohomology (n + 1) b (L.relativeToAbsolute i (n + 1) x) = 0) :
    ∃ y : ((L.pullback b).pullback i').cohomology n,
      (L.pullback b).relativeδ i' n y = L.relativeCohomologyPull s (n + 1) x :=
  (ShortComplex.ab_exact_iff _).mp ((L.pullback b).relative_exact₁ i' n) _
    ((ConcreteCategory.congr_hom (L.relativeToAbsolute_naturality s (n + 1)) x).trans hx)

/-- A class coming from the subspace dies as soon as that preimage extends. -/
theorem relativeCohomologyPull_eq_zero_of_lift [Mono i] [Mono i']
    (y : (L.pullback i).cohomology n) (w : (L.pullback b).cohomology n)
    (hw : (L.pullback b).pullCohomology n i' w = L.relativeBoundaryPull s n y) :
    L.relativeCohomologyPull s (n + 1) (L.relativeδ i n y) = 0 :=
  (ConcreteCategory.congr_hom (L.relativeδ_naturality s n) y).trans
    ((congrArg ((L.pullback b).relativeδ i' n) hw.symm).trans
      (ConcreteCategory.congr_hom ((L.pullback b).pullCohomology_relativeδ i' n) w))

/-- The two-step vanishing criterion with a fixed preimage and a given second square. -/
theorem relativeCohomologyPull_comp_eq_zero_of_lift [Mono i'] [Mono i'']
    (t : CommSq a' i'' i' b') (x : L.relativeCohomology i (n + 1))
    (y : ((L.pullback b).pullback i').cohomology n)
    (hy : (L.pullback b).relativeδ i' n y = L.relativeCohomologyPull s (n + 1) x)
    (w : ((L.pullback b).pullback b').cohomology n)
    (hw : ((L.pullback b).pullback b').pullCohomology n i'' w =
      (L.pullback b).relativeBoundaryPull t n y) :
    L.relativeCohomologyPull (t.horiz_comp s) (n + 1) x = 0 :=
  (ConcreteCategory.congr_hom (L.relativeCohomologyPull_comp s t (n + 1)) x).trans
    ((congrArg ((L.pullback b).relativeCohomologyPull t (n + 1)) hy.symm).trans
      ((L.pullback b).relativeCohomologyPull_eq_zero_of_lift t y w hw))

end EtaleHomotopy.LocalSystem
