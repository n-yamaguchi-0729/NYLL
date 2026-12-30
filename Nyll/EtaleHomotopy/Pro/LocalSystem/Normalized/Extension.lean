/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.SolutionComparison

/-!
# Extending a normalized primitive up to coboundary

At a source stage suppose we have a normalized primitive of the given
cocycle. Cohomology isomorphisms give a primitive on a target stage and a
cochain witnessing agreement after refinement. The map between the two
refined stages represents the given pro-map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open EtaleHomotopy.Pro.Slice

universe w t u

namespace EtaleHomotopy.ProSSet

variable {S : SSet.{u}} (L : LocalSystem S Ab.{u}) {n : ℕ}
  (z : L.normalizedCocycles (n + 1))
  {P Q : Pro.{w, t} SSet.{u}} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S} (f : P ⟶ Q)
  (h : f.pull (Q.stage j c) = P.stage i b)

/-- Extension of a solution of the pulled-back equation `du = z` modulo
a coboundary, with all representatives specified on actual stages. -/
theorem exists_normalized_extension [IsIso (localCohomologyPullback n L f h)]
    [IsIso (localCohomologyPullback (n + 1) L f h)] (R : Over i)
    (v : (L.pullback ((overStage P b).diagram.obj R).hom).normalizedCochains.X n)
    (hv : (L.pullback ((overStage P b).diagram.obj R).hom).normalizedCochains.d n (n + 1) v =
      (L.pullNormalizedCocycle z ((overStage P b).diagram.obj R).hom).val) :
    let p := (overStage P b).diagram
    let q := (overStage Q c).diagram
    ∃ (V : Over j) (u : (L.pullback (q.obj V).hom).normalizedCochains.X n),
      (L.pullback (q.obj V).hom).normalizedCochains.d n (n + 1) u =
        (L.pullNormalizedCocycle z (q.obj V).hom).val ∧
      ∃ (U : Over i) (r : U ⟶ R) (l : p.obj U ⟶ q.obj V),
        P.stage U.left l.left = f.app V.left ∧
        ∃ w : (L.pullback (p.obj U).hom).normalizedCochains.X (n - 1),
          (L.pullback (p.obj U).hom).normalizedCochains.d (n - 1) n w =
            (LocalSystem.normalizedCochainsMap (L.pullAlong l.left (Over.w l))).f n u -
            (LocalSystem.normalizedCochainsMap
              (L.pullAlong (p.map r).left (Over.w (p.map r)))).f n v := by
  let p := (overStage P b).diagram
  let q := (overStage Q c).diagram
  have ha := (ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_sliceCoefficients_pullback L f h n)
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_sliceCoefficients_pullback L f h (n + 1))
  let x := (L.pullback (p.obj R).hom).normalizedSolutionOf
    (L.pullNormalizedCocycle z (p.obj R).hom) v hv
  obtain ⟨V, y, U, r, l, hl, e⟩ := (L.normalizedObstruction z).exists_stage_solution
    f h ha.surjective hb.injective R x
  obtain ⟨u, hu, hu'⟩ := (L.pullback (q.obj V).hom).exists_normalizedSolutionOf
    (L.pullNormalizedCocycle z (q.obj V).hom) y
  refine ⟨V, u, hu, U, r, l, hl, (L.overSolutions_map_eq_iff z l (p.map r) u v hu hv).mp ?_⟩
  exact (congrArg ((L.overSolutions z).map l.op) hu').trans e

end EtaleHomotopy.ProSSet
