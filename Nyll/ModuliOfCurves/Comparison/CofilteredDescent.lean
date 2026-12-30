/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Approximation
public import Nyll.ModuliOfCurves.Comparison.AdmittingModels

/-!
# Restriction from a diagram to its models

First restrict to the sieve of all tests admitting a
factorization through a model. On the sieve, cofiltered approximation
handles the remaining restriction.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w v' w'

namespace Approximation

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {j : E ⥤ D}

variable (r : D ⥤ Scheme.{u}) (P : ObjectProperty D)

/-- To descend covers to models it suffices to descend to their sieve and
to exhibit compatible binary products and equalizers on the model category. -/
theorem of_sieve [HasBinaryProducts P.FullSubcategory] [HasEqualizers P.FullSubcategory]
    [PreservesLimitsOfShape (Discrete WalkingPair) P.ι]
    [PreservesLimitsOfShape WalkingParallelPair P.ι]
    [(Cover.restrict r (admits P).ι).IsEquivalence] :
    (Cover.restrict r P.ι).IsEquivalence := by
  have : ∀ a, IsCofiltered (StructuredArrow a (toSieve P)) := cofiltered_models P
  have := restrict_equivalence ((admits P).ι ⋙ r) (toSieve P)
  exact inferInstanceAs
    (Cover.restrict r (admits P).ι ⋙ Cover.restrict ((admits P).ι ⋙ r) (toSieve P)).IsEquivalence

end Approximation

end Nyll.ModuliOfCurves.Comparison
