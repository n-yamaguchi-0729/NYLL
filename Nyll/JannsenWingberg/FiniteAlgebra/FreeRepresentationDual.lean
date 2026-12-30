/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationDual
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # The contragredient of finitely many regular copies -/

public section

namespace Representation

open scoped MonoidAlgebra

/-- The permutation basis of a finite free representation identifies it with
its contragredient, preserving the same finite regular multiplicity. -/
noncomputable def freeEquivDual (k G ι : Type*) [CommSemiring k] [Group G]
    [Finite G] [Finite ι] : (free k G ι).Equiv (free k G ι).dual := by
  classical
  let b : Module.Basis (ι × G) k (ι →₀ k[G]) :=
    (Finsupp.basis fun _ : ι => MonoidAlgebra.basis G k).reindex
      (_root_.Equiv.sigmaEquivProd ι G)
  let ρ := free k G ι
  have hb (i : ι × G) : b i = Finsupp.single i.1 (MonoidAlgebra.single i.2 (1 : k)) := by
    exact (Module.Basis.reindex_apply (Finsupp.basis fun _ : ι => MonoidAlgebra.basis G k)
      (_root_.Equiv.sigmaEquivProd ι G) i).trans
      (congrFun (Finsupp.coe_basis fun _ : ι => MonoidAlgebra.basis G k)
        ((_root_.Equiv.sigmaEquivProd ι G).symm i))
  have hBasis (g : G) (i : ι × G) : ρ g (b i) = b (i.1, g * i.2) := by
    rw [hb, free_single_single, hb]
  refine Representation.Equiv.mk b.toDualEquiv fun g => b.ext fun i => b.ext fun j => ?_
  change b.toDualEquiv (ρ g (b i)) (b j) = b.toDualEquiv (b i) (ρ g⁻¹ (b j))
  rw [hBasis, hBasis]
  change b.dualBasis (i.1, g * i.2) (b j) = b.dualBasis i (b (j.1, g⁻¹ * j.2))
  rw [b.dualBasis_apply_self, b.dualBasis_apply_self]
  have h : (j.1, g⁻¹ * j.2) = i ↔ j = (i.1, g * i.2) := by
    constructor
    · intro hij
      apply Prod.ext
      · have hfst := congrArg (Prod.fst : ι × G → ι) hij
        exact hfst
      · exact inv_mul_eq_iff_eq_mul.mp (congrArg Prod.snd hij)
    · intro hij
      apply Prod.ext
      · have hfst := congrArg (Prod.fst : ι × G → ι) hij
        exact hfst
      · exact inv_mul_eq_iff_eq_mul.mpr (congrArg Prod.snd hij)
  simp only [h]

end Representation
