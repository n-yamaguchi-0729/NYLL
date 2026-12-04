/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.Criterion
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Geometrically connected abelian scheme fibres -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

universe u

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

/-- For the original relative group law, the connected fibres of an abelian
scheme are geometrically connected. -/
theorem geometricallyConnected_of_groupLaw
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f) :
    GeometricallyConnected f := by
  let : IsProper f := hA.proper
  let : Smooth f := hA.smooth
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber f).mpr
  intro s
  have hConnected : ConnectedSpace ↥(f.fiber s) :=
    (f.fiberHomeo s).connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp (hA.connectedFibres s))
  let B := Spec (CommRingCat.of R)
  let Ls : RelativeGroupLaw (B.residueField s) (f.fiberToSpecResidueField s) :=
    L.baseChange (B.fromSpecResidueField s)
  have hFinite : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (B.fromSpecResidueField s)))
  have hQC : QuasiCompact (f.fiberToSpecResidueField s) :=
    inferInstanceAs (QuasiCompact (Limits.pullback.snd f (B.fromSpecResidueField s)))
  open NeronModelInfra.ReductionCriterion.Properness.ProperTransfer in
  exact @geometricallyConnected_of_connectedSpace (B.residueField s) _ (f.fiber s)
    (f.fiberToSpecResidueField s) hFinite hQC hConnected Ls

end GoodReductionJacobian.AbelianSchemePropertyBundle
