/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.Weakly
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.IndEtale
import StacksFrontier.RingTheory.Etale.IndEtaleUniverse
import StacksFrontier.RingTheory.WeaklyEtale.StrictlyHenselian
public import Nyll.SchemeTheory.FiniteEtale.Henselian.PointedEtale

/-!
# A chosen closed factor of a finite etale algebra over a strict Henselian base

Localization at a specified prime over the closed point gives a local
weakly étale algebra. Stacks identifies it with the strictly Henselian base.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe u v

/-- A weakly étale algebra over a strictly Henselian local ring has
the original base as local ring at any point over the closed point. -/
theorem strictHenselian_weaklyEtale_localization_bijective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    (h : Algebra.WeaklyEtale R S)
    (q : Ideal S) [q.IsPrime] [q.LiesOver (IsLocalRing.maximalIdeal R)] :
    Function.Bijective (algebraMap R (Localization.AtPrime q)) := by
  have : Algebra.WeaklyEtale R S := h
  have : Algebra.WeaklyEtale S (Localization.AtPrime q) :=
    Algebra.weaklyEtale_of_ind_etale (StacksDraft.indEtale_atPrime q)
  have : IsLocalHom (algebraMap R (Localization.AtPrime q)) :=
    isLocalHom_algebraMap_localizationAtPrime_of_liesOver_maximalIdeal q
  exact bijective_algebraMap_of_weaklyEtale_of_isLocalHom R (Localization.AtPrime q)
    (Algebra.WeaklyEtale.trans R S (Localization.AtPrime q))

/-- The specified closed localization of an étale algebra is canonically
isomorphic to the strictly Henselian base. -/
theorem strictHenselian_finiteEtale_localizationAlgEquiv_of_primesOver
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [Algebra.Etale R S]
    (q : (IsLocalRing.maximalIdeal R).primesOver S) :
    Nonempty (R ≃ₐ[R] Localization.AtPrime q.val) :=
  ⟨AlgEquiv.ofBijective (Algebra.ofId R (Localization.AtPrime q.val))
    (strictHenselian_weaklyEtale_localization_bijective (R := R) inferInstance q.val)⟩

end EtaleFundamentalGroups

end
