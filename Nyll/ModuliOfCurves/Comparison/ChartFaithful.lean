/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.RationalDetection
public import Nyll.ModuliOfCurves.Comparison.FiniteTypeTests
public import Nyll.ModuliOfCurves.Comparison.FullyFaithful
public import Nyll.ModuliOfCurves.Covers.Components

/-!
# Faithfulness of Betti realization on affine finite type tests
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

/-- Chartwise reflection of isomorphisms suffices for the entire diagram. -/
instance Transport.coverFunctor_reflectsIsomorphisms
    {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
    {Ω : Type u} [Field Ω] (T : Transport r P Ω)
    [∀ d, (T.realize d).ReflectsIsomorphisms] : T.coverFunctor.ReflectsIsomorphisms where
  reflects {X Y} a h := by
    apply Cover.isIso_of_evaluation
    intro d
    have : IsIso ((T.realize d).map ((Cover.evaluation r d).map a)) := by
      have (x : P.obj d) : IsIso (((T.realize d).map ((Cover.evaluation r d).map a)).app x) :=
        (evaluate P ⟨d, x⟩).map_isIso (T.coverFunctor.map a)
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso _ (T.realize d)

namespace FiniteTypeTests

variable {k : Type u} [NormedField k] [ProperSpace k] [IsAlgClosed k]
  {D : Type w} [Category.{v} D] (q : D ⥤ Over (Spec (.of k)))

/-- The path realization on one test is faithful. No connectedness
or reducedness is required of this affine scheme. -/
instance betti_faithful (d : Tests q) : ((betti q).realize d).Faithful where
  map_injective {U V} a b h := by
    let r := ((scheme q).obj d).hom
    have : LocallyOfFiniteType r := d.property.2
    apply finiteEtale_hom_ext r a b
    intro x
    exact congrArg (fun f : ((betti q).realize d).obj U ⟶ ((betti q).realize d).obj V =>
      f.app (FundamentalGroupoid.mk x)) h

/-- An isomorphism after path realization is already an isomorphism of covers. -/
instance betti_reflectsIsomorphisms (d : Tests q) :
    ((betti q).realize d).ReflectsIsomorphisms where
  reflects {U V} a h := by
    let r := ((scheme q).obj d).hom
    have : LocallyOfFiniteType r := d.property.2
    apply isIso_of_rational_fibers r a
    intro x
    exact NatIso.isIso_app_of_isIso (((betti q).realize d).map a) (FundamentalGroupoid.mk x)

end FiniteTypeTests

end Nyll.ModuliOfCurves.Comparison
