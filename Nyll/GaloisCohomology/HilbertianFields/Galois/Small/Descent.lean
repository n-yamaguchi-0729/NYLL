/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Small.HilbertPoint
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Basic

/-!
# Descent of Hilbert sets through a small Galois extension

Fried–Jarden, Proposition 19.2.1, with an arbitrary intermediate field
in place of the top field.
-/

@[expose] public section

namespace HilbertianFields

open Filter ProCGroups.FiniteGeneration

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Every separable Hilbert set in a subextension of a small Galois
extension contains a separable Hilbert set of the ground field. -/
theorem tendsto_hilbertFilter_of_small (L : Type*) [Field L] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K L] (h : HasFiniteOpenSubgroupsOfIndex Gal(L/K))
    (ι : Type*) :
    Tendsto (fun a => algebraMap K E ∘ a) (hilbertFilter K ι) (hilbertFilter E ι) :=
  (tendsto_hilbertFilter_iff _).mpr fun _ hx => hx.subextension_of_small E L h

/-- A ring of specializations may be kept over all subextensions of a
small Galois extension. -/
theorem IsHilbertianOver.subextension_of_small {R : Type*} [CommRing R] [Algebra R K]
    [Algebra R E] [IsScalarTower R K E] (hK : IsHilbertianOver R K)
    (L : Type*) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [IsGalois K L]
    (h : HasFiniteOpenSubgroupsOfIndex Gal(L/K)) : IsHilbertianOver R E :=
  hK.of_tendsto fun ι _ => tendsto_hilbertFilter_of_small L h ι

end HilbertianFields
