/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.CofilteredDescent
public import Nyll.ModuliOfCurves.Covers.Descent

/-!
# Local existence of models on the fppf site

Pulling a test back preserves the existence of a map to a model.
Thus this property cuts out a category fibered in groupoids. Local
existence now supplies the essential surjectivity required for descent.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open CategoryTheory.Functor

namespace Approximation

universe u v t

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type v} [Category.{max u t} D]
  {p : D ⥤ BigFppfOver B S hS} (hp : p.IsFiberedInGroupoids) (P : ObjectProperty D)

include hp

theorem sieve_fibred : ((admits P).ι ⋙ p).IsFiberedInGroupoids where
  exists_lift := by
    intro V U f a ha
    obtain ⟨b, g, hg⟩ := hp.exists_lift f a.obj ha
    exact ⟨⟨b, admits_of_map P g a.property⟩, ObjectProperty.homMk g,
      IsHomLift.of_fac _ _ _ (IsHomLift.domain_eq p f g)
        (IsHomLift.codomain_eq p f g) (IsHomLift.fac p f g)⟩
  unique_lift := by
    intro a b c f g k hk
    obtain ⟨l, ⟨hl, hlf⟩, hu⟩ := hp.unique_lift f.hom g.hom k hk
    exact ⟨ObjectProperty.homMk l, ⟨hl, ObjectProperty.hom_ext _ hlf⟩,
      fun m hm => ObjectProperty.hom_ext _ (hu m.hom ⟨hm.1, congrArg (·.hom) hm.2⟩)⟩

theorem inclusion_fibred : ((admits P).ι ⋙ p).IsFibredOneMorphism p (admits P).ι where
  comp_eq := rfl
  map_isStronglyCartesian := by
    intro _ _ f _ _ a ha
    have := ha.toIsHomLift
    have := Functor.isHomLift_map_of_comp_eq (show (admits P).ι ⋙ p = _ from rfl) f a
    exact hp.isStronglyCartesian_homLift f ((admits P).ι.map a)

variable [p.IsFibered]

/-- Every test locally maps to a test having the chosen property. -/
def LocallyModeled (p : D ⥤ BigFppfOver B S hS) [p.IsFibered] (P : ObjectProperty D) : Prop :=
  ∀ (U : BigFppfOver B S hS) (x : p.Fiber U), ∃ R ∈ BigFppfOver.topology B S hS U,
    ∀ ⦃V : BigFppfOver B S hS⦄ ⦃f : V ⟶ U⦄, R.arrows f →
      admits P (Functor.pullbackFiber p x f).val

/-- The sieve is sufficient for reconstruction by fppf descent. -/
theorem restrict_sieve (h : LocallyModeled p P) :
    (Cover.restrict (p ⋙ BigFppfOver.toScheme B S hS) (admits P).ι).IsEquivalence := by
  have : ((admits P).ι ⋙ p).IsFibered := (sieve_fibred hp P).isFibered
  refine Cover.restrict_descent_of_fullyFaithful.{u, v, v, t} hp (sieve_fibred hp P)
    (inclusion_fibred hp P) ?_
  intro U x
  obtain ⟨R, hR, h'⟩ := h U x
  refine ⟨R, hR, ?_⟩
  intro V f hf
  let z := Functor.pullbackFiber p x f
  exact ⟨⟨⟨z.val, h' hf⟩, z.property⟩, ⟨Iso.refl _⟩⟩

/-- Cover descent to any full collection of locally available models with
the two indicated kinds of limits. -/
theorem restrict_models [HasBinaryProducts P.FullSubcategory] [HasEqualizers P.FullSubcategory]
    [PreservesLimitsOfShape (Discrete WalkingPair) P.ι]
    [PreservesLimitsOfShape WalkingParallelPair P.ι] (h : LocallyModeled p P) :
    (Cover.restrict (p ⋙ BigFppfOver.toScheme B S hS) P.ι).IsEquivalence := by
  have := restrict_sieve hp P h
  exact of_sieve _ P

end Approximation

end Nyll.ModuliOfCurves.Comparison
