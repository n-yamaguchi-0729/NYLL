/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Equivalence

/-!
# Homotopy inverses and cancellation

Compatible one-sided homotopy inverses suffice to prove a homotopy
equivalence. These cancellation lemmas apply both to individual
stages and to the induced maps on colimits.
-/

@[expose] public section

noncomputable section

open ContinuousMap

namespace EtaleHomotopy.CW

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem inverse_unique {f : C(X, Y)} {g h : C(Y, X)}
    (hg : (g.comp f).Homotopic (ContinuousMap.id _))
    (hh : (f.comp h).Homotopic (ContinuousMap.id _)) : g.Homotopic h :=
  ((Homotopic.refl g).comp hh.symm).trans (hg.comp (Homotopic.refl h))

/-- A left homotopy inverse which itself admits a left homotopy inverse
is a two-sided homotopy inverse. -/
theorem equivMap_of_left {f : C(X, Y)} {g : C(Y, X)} {h : C(X, Y)}
    (hg : (g.comp f).Homotopic (ContinuousMap.id _))
    (hh : (h.comp g).Homotopic (ContinuousMap.id _)) : EquivMap f :=
  ⟨⟨f, g, hg, ((inverse_unique hh hg).symm.comp (Homotopic.refl g)).trans hh⟩, rfl⟩

namespace EquivMap

variable {f : C(X, Y)} {g : C(Y, X)}

/-- Every left homotopy inverse of a homotopy equivalence is itself a
homotopy equivalence. -/
theorem left_inverse (hf : EquivMap f) (hg : (g.comp f).Homotopic (ContinuousMap.id _)) :
    EquivMap g := by
  obtain ⟨e, rfl⟩ := hf
  exact (show EquivMap e.invFun from ⟨e.symm, rfl⟩).homotopic
    (inverse_unique hg e.right_inv).symm

/-- Cancel a homotopy equivalence on the left. -/
theorem cancel_left {k : C(Y, Z)} (hk : EquivMap k) (h : EquivMap (k.comp f)) :
    EquivMap f := by
  obtain ⟨e, rfl⟩ := hk
  have hi : EquivMap e.invFun := ⟨e.symm, rfl⟩
  exact (hi.comp h).homotopic (e.left_inv.comp (Homotopic.refl f))

/-- Cancel a homotopy equivalence on the right. -/
theorem cancel_right {k : C(Y, Z)} (hf : EquivMap f) (h : EquivMap (k.comp f)) :
    EquivMap k := by
  obtain ⟨e, rfl⟩ := hf
  have hi : EquivMap e.invFun := ⟨e.symm, rfl⟩
  exact (h.comp hi).homotopic ((Homotopic.refl k).comp e.right_inv)

end EquivMap

end EtaleHomotopy.CW
