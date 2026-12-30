/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Smooth.Flat
public import Nyll.SchemeTheory.FiniteEtale.Henselian.PointedEtale

/-!
# Local etale algebras over a discrete valuation ring

Stacks proves DVR ascent and preservation of uniformizers for flat,
essentially finite type, formally unramified local algebras. This applies
also to a localization over the closed point.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing

universe u v

/-- A local, flat, essentially finite type, formally unramified algebra over a discrete
valuation ring is a discrete valuation ring.  These are exactly the pieces
of etaleness used by the proof; this form remains applicable to arbitrary
prime localizations, whose map need not itself be presented as an `Etale`
instance. -/
theorem
    isDiscreteValuationRing_of_flat_of_formallyUnramified_of_isLocalHom
    {V : Type u} {C : Type v}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing C] [Algebra V C] [IsLocalRing C]
    [Algebra.EssFiniteType V C] [Module.Flat V C]
    [Algebra.FormallyUnramified V C]
    [IsLocalHom (algebraMap V C)] :
    ∃ hdomainC : IsDomain C,
      letI : IsDomain C := hdomainC
      IsDiscreteValuationRing C := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨hdom, hdvr, _, _⟩ := IsDiscreteValuationRing.of_formallyUnramified (S := C) hπ
  exact ⟨hdom, hdvr⟩

/-- A prime localization of an etale algebra over a discrete valuation ring
is a discrete valuation ring whenever the prime lies over the closed point.
The localized algebra need not be module-finite over the base. -/
theorem
    exists_isDiscreteValuationRing_localizationAtPrime_of_etale_liesOver_maximalIdeal
    {V : Type u} {E : Type v}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing E] [Algebra V E] [Algebra.Etale V E]
    (q : Ideal E) [q.IsPrime]
    [q.LiesOver (IsLocalRing.maximalIdeal V)] :
    ∃ hdomain : IsDomain (Localization.AtPrime q),
      letI : IsDomain (Localization.AtPrime q) := hdomain
      IsDiscreteValuationRing (Localization.AtPrime q) := by
  let C := Localization.AtPrime q
  let : Algebra.EssFiniteType V C :=
    Algebra.EssFiniteType.comp V E C
  let : Module.Flat E C := IsLocalization.flat C q.primeCompl
  let : Module.Flat V C := Module.Flat.trans V E C
  let : Algebra.FormallyUnramified V C :=
    Algebra.FormallyUnramified.comp V E C
  let : IsLocalHom (algebraMap V C) :=
    isLocalHom_algebraMap_localizationAtPrime_of_liesOver_maximalIdeal
      (R := V) (S := E) q
  exact
    isDiscreteValuationRing_of_flat_of_formallyUnramified_of_isLocalHom
      (V := V) (C := C)

/-- A local etale algebra over a discrete valuation ring is a discrete
valuation ring.  No module-finiteness of the target is required. -/
theorem isDiscreteValuationRing_of_etale_of_isLocalHom
    {V : Type u} {C : Type v}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing C] [Algebra V C] [IsLocalRing C]
    [Algebra.Etale V C] [IsLocalHom (algebraMap V C)] :
    ∃ hdomainC : IsDomain C,
      letI : IsDomain C := hdomainC
      IsDiscreteValuationRing C := by
  exact
    isDiscreteValuationRing_of_flat_of_formallyUnramified_of_isLocalHom
      (V := V) (C := C)

end EtaleFundamentalGroups

end
