/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.EffectiveAtlas
public import Nyll.EtaleHomotopy.Fibration.CopiesGeometry
public import StacksFrontier.AlgebraicGeometry.Descent.SeparatedQuasiFiniteSchemeDescent

/-!
# Effectivity for arbitrary discrete groups

The fold map from the disjoint union of copies of the covering
scheme is separated, locally quasi-finite and locally of finite
type. Thus Stacks 02W8 applies to its descent datum, with no
finiteness assumption on the group.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.CoverCocycle

theorem nonempty_realization {G : Type u} [Group G] {S U : Scheme.{u}} {f : U ⟶ S}
    [Etale f] [Surjective f] (C : CoverCocycle G f) : Nonempty C.Realization := by
  apply nonempty_realization_of_effective
  refine DescentData.isFamilyEffective_of_forall_isSeparated_of_locallyQuasiFinite
    (fun _ : Unit => f) ?_ C.datum (fun _ => inferInstanceAs (IsSeparated (Copies.fold U G)))
    (fun _ => inferInstanceAs (LocallyQuasiFinite (Copies.fold U G)))
    (fun _ => inferInstanceAs (LocallyOfFiniteType (Copies.fold U G)))
  rw [Presieve.ofArrows_pUnit]
  exact f.singleton_mem_fppfPrecoverage

end EtaleHomotopy.CoverCocycle
