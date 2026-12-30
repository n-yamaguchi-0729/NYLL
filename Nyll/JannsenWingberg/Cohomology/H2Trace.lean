/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.H2KernelCharacterQuotient
public import Nyll.JannsenWingberg.Cohomology.CocycleLiftTransport
public import Nyll.JannsenWingberg.Cohomology.TraceOfRestriction

/-! # The degree-two trace from exact evaluated restrictions -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

attribute [local instance] continuousH1ZModModule

universe u

variable {p : ℕ} {U Q : Type u}
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  [LocallyCompactSpace U] [LocallyCompactSpace Q]
  {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- An exact evaluated restriction image gives a faithful trace on continuous degree-two
cohomology. The value of the trace is independent of the choice of cocycle lift. -/
theorem exists_injective_h2Trace_of_exact_restriction
    (q : U →ₜ* Q) (hq : Function.Surjective q)
    (hU : ∀ x : continuousCohomologyZModPLifted p U 2, x = 0)
    (i : invariantKernelCharacters p q.toMonoidHom.ker →ₗ[ZMod p] V)
    (w : V →ₗ[ZMod p] ZMod p) (hi : Function.Injective i)
    (hExact : LinearMap.range (i.comp (invariantKernelCharacterRestriction p q.toMonoidHom.ker)) =
      LinearMap.ker w) :
    ∃ tr : continuousCohomologyZModPLifted p Q 2 →ₗ[ZMod p] ZMod p,
      Function.Injective tr ∧
      ∀ (z : trivialZModPCocyclesLifted p Q 2) (l : U →ₜ* H2CocycleExtension z)
        (hl : (H2CocycleExtension.projection z).comp l = q),
        tr (ContinuousCohomology.π (trivialZModPLifted p Q) 2 z) =
          w (i (invariantKernelCharacterOfLift q z l hl)) := by
  obtain ⟨L, hL, hFormula⟩ := exists_injective_integralH2ToKernelCharacterQuotient q hq hU
  obtain ⟨ν, hν, hνinj⟩ :=
    exists_injective_trace_on_restriction_quotient _ i w hi hExact
  refine ⟨ν.comp L, hνinj.comp hL, ?_⟩
  intro z l hl
  change ν (L (ContinuousCohomology.π (trivialZModPLifted p Q) 2 z)) = _
  rw [hFormula z l hl]
  exact DFunLike.congr_fun hν _

end JannsenWingberg
