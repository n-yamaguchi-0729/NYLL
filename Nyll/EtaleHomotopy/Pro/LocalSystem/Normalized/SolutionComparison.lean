/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Over
public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProPullback

/-!
# Comparing normalized primitives along a pro-map

Cohomology isomorphisms in the two relevant degrees suffice to pull
back classes of primitives bijectively. At an individual stage the
agreement condition is the existence of a normalized coboundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

variable {S : SSet.{u}} (L : LocalSystem S Ab.{u}) {n : ℕ}
  (z : L.normalizedCocycles (n + 1))

namespace LocalSystem

/-- Compare two stage solutions after pulling them back to a common object. -/
theorem overSolutions_map_eq_iff {U V R : Over S} (l : U ⟶ V) (r : U ⟶ R)
    (u : (L.pullback V.hom).normalizedCochains.X n)
    (v : (L.pullback R.hom).normalizedCochains.X n)
    (hu : (L.pullback V.hom).normalizedCochains.d n (n + 1) u =
      (L.pullNormalizedCocycle z V.hom).val)
    (hv : (L.pullback R.hom).normalizedCochains.d n (n + 1) v =
      (L.pullNormalizedCocycle z R.hom).val) :
    (L.overSolutions z).map l.op
      ((L.pullback V.hom).normalizedSolutionOf (L.pullNormalizedCocycle z V.hom) u hu) =
    (L.overSolutions z).map r.op
      ((L.pullback R.hom).normalizedSolutionOf (L.pullNormalizedCocycle z R.hom) v hv) ↔
    ∃ w : (L.pullback U.hom).normalizedCochains.X (n - 1),
      (L.pullback U.hom).normalizedCochains.d (n - 1) n w =
        (normalizedCochainsMap (L.pullAlong l.left (Over.w l))).f n u -
        (normalizedCochainsMap (L.pullAlong r.left (Over.w r))).f n v := by
  have p := normalizedSolutionMap_of (L.pullAlong l.left (Over.w l))
    (L.pullAlong_pullNormalizedCocycle z _ _) u hu
  have q := normalizedSolutionMap_of (L.pullAlong r.left (Over.w r))
    (L.pullAlong_pullNormalizedCocycle z _ _) v hv
  exact (Iff.of_eq (congrArg₂ Eq p q)).trans
    ((L.pullback U.hom).normalizedSolutionOf_eq_iff _ _ _ _ _)

end LocalSystem

namespace ProSSet

variable {P Q : Pro.{w, t} SSet.{u}} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S} (f : P ⟶ Q)
  (h : f.pull (Q.stage j c) = P.stage i b)

/-- Transfer a continuous cohomology equivalence to the slice presentation. -/
theorem isIso_sliceCoefficients_pullback (n : ℕ)
    [IsIso (localCohomologyPullback n L f h)] :
    IsIso (Pro.Slice.pullback (sliceCoefficients.{max w t} n L) f h) := by
  have e : Pro.Slice.pullback (sliceCoefficients.{max w t} n L) f h =
      (localCohomologyOverIso n L c).inv ≫ localCohomologyPullback n L f h ≫
        (localCohomologyOverIso n L b).hom := by
    rw [localCohomologyPullback, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- A cohomology equivalence in consecutive degrees induces a bijection
on classes of solutions for a normalized cocycle. -/
theorem isIso_overSolutions_pullback [IsIso (localCohomologyPullback n L f h)]
    [IsIso (localCohomologyPullback (n + 1) L f h)] :
    IsIso (Pro.Slice.pullback (L.overSolutions z ⋙ uliftFunctor.{max w t}) f h) := by
  have ha := isIso_sliceCoefficients_pullback L f h n
  have hb := isIso_sliceCoefficients_pullback L f h (n + 1)
  unfold sliceCoefficients at ha hb
  exact (L.normalizedObstruction z).isIso_pullback f h

end ProSSet

end EtaleHomotopy
