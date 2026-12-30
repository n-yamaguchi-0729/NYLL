/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Cartesian
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedQuasiFiniteEtaleDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSheafAlgebraicCriterionTag076M

/-!
# Separation and the convention on algebraic spaces

The Stacks Project definition imposes no quasi-separatedness condition.
Here a separated relative curve gives separated configuration spaces.
If the base is absolutely quasi-separated we get the additional condition
used in Knutson. The last criterion starts from a sheaf and an atlas,
using the quotient theorem through Tag 076M.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y) (hp : Space.IsSeparated B S hS p)
  (ι : Type) [Finite ι]

include hp

/-- Separation passes to finite powers, including the empty power. -/
theorem power_separated : Space.IsSeparated B S hS (proj p ι) := by
  refine Finite.induction_empty_option
    (P := fun α => Space.IsSeparated B S hS (proj p α)) ?_ ?_ ?_ ι
  · intro α β e h
    exact Space.isSeparated_comp B S hS (powerIso p e).hom (proj p α)
      (Space.isSeparated_of_isIso B S hS _) h
  · exact Space.isSeparated_of_isIso B S hS (emptyPowerIso p).hom
  · intro α _ h
    have hb := power_isPullback p α
    have he : Space.IsSeparated B S hS (eval p (none : Option α)) := by
      rw [← hb.isoPullback_hom_snd]
      exact Space.isSeparated_comp B S hS _ _
        (Space.isSeparated_of_isIso B S hS _) (Space.isSeparated_pullbackSnd B S hS p h)
    rw [← eval_over p (none : Option α)]
    exact Space.isSeparated_comp B S hS _ _ he hp

/-- Removing the partial diagonals preserves relative separation. -/
theorem configuration_separated : Space.IsSeparated B S hS (structureMap p ι) :=
  Space.isSeparated_comp B S hS (configuration p ι).ι (proj p ι)
    (Space.isSeparated_of_mono (configuration p ι).ι inferInstance) (power_separated p hp ι)

/-- Under the extra hypothesis on the base, the total configuration space
satisfies the quasi-separatedness condition over the terminal scheme. -/
theorem configuration_quasiSeparated (hZ : B.Contains (⊤_ Scheme.{u}))
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hq : Space.IsAbsolutelyQuasiSeparated B S hS hZ Y) :
    Space.IsAbsolutelyQuasiSeparated B S hS hZ (configuration p ι).toFunctor :=
  Space.isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ
    (configuration_open p hX hY hp ι).1 hq
    (Space.isQuasiSeparated_of_isSeparated B S hS (configuration_separated p hp ι))

/-- Input by an étale sheaf with representable diagonal and an étale atlas.
Tag 076M uses the étale equivalence relation quotient of Tag 02WW. -/
theorem configuration_of_atlas (hZ : B.Contains (⊤_ Scheme.{u}))
    (hX : Presheaf.IsSheaf ((etaleTopology B).over (B.obj hS)) X)
    (hdiag : yoneda.relativelyRepresentable (diag X))
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (hs : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) a)
    (he : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) a)
    (hY : IsAlgebraicSpace B S hS Y) (hq : Space.IsAbsolutelyQuasiSeparated B S hS hZ Y) :
    IsAlgebraicSpace B S hS (configuration p ι).toFunctor ∧
      Space.IsAbsolutelyQuasiSeparated B S hS hZ (configuration p ι).toFunctor := by
  have hx := Space.isAlgebraicSpace_of_isSheaf_etale B S hS X hX hdiag ⟨U, a, hs, he⟩
  exact ⟨(configuration_open p hx hY hp ι).1, configuration_quasiSeparated p hp ι hZ hx hY hq⟩

end Nyll.ModuliOfCurves.Spaces
