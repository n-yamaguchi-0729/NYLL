/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.ConfigurationFiber
public import Nyll.ModuliOfCurves.Stacks.Empty
public import Nyll.ModuliOfCurves.Stacks.Forget
public import StacksFrontier.AlgebraicGeometry.Quot.ModuliSmoothCurvesOfGenus
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalenceUniverses
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableMorphismAlgebraicStackUniverses

/-!
# Smooth curves of genus g with n ordered markings

We use the fiber-genus definition in Tag 0E82. Its small-hom comparison
is over the big fppf site of the integers. The points are sections of
the original algebraic spaces, disjoint on every test scheme. The two
representability statements need no hypothesis on g or on n.

The algebraicity and DM implications below are separate from the
unpointed theorems. In genus zero or one one cannot in general assume
that the unmarked category is Deligne–Mumford.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry

universe u w

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g : ℕ)

theorem locallySmall_smoothCurves :
    LocallySmall.{u} (moduliSmoothCurvesOfGenus B hZ g).val.obj := by
  let : LocallySmall.{u} (CurveFamily B hZ) := locallySmall_curveFamily B hZ
  let P : ObjectProperty (CurveFamily B hZ) := IsSmoothH0FamilyOfFibreGenus B hZ g
  exact inferInstanceAs (LocallySmall.{u} P.FullSubcategory)

attribute [local instance] locallySmall_smoothCurves

/-- A small-hom model of the category of genus-g smooth curves of Tag 0E82. -/
def unpointed := Stack.shrinkHomsCFG B integerBase hZ (moduliSmoothCurvesOfGenus B hZ g)

/-- Shrinking the hom sets does not change the category over the site. -/
def unpointedEquivalence :
    StacksRepresentableCFG.EquivalenceOver (moduliSmoothCurvesOfGenus B hZ g).val.p
      (unpointed B hZ g).val.p :=
  StacksRepresentableCFG.shrinkHomsEquivalenceOver.{u} (moduliSmoothCurvesOfGenus B hZ g).val.p

/-- The inclusion into the small category of curves, induced by the actual genus locus. -/
def genusInclusion : unpointed B hZ g ⟶ curvesSmall B hZ := by
  let : LocallySmall.{u} (curvesFiberedCategory B hZ).val.obj := locallySmall_curveFamily B hZ
  exact Stack.shrinkHomsHom B integerBase hZ (moduliSmoothCurvesOfGenusInclusion B hZ g)

variable (n : ℕ)

/-- Smooth proper curves of genus g with n ordered pairwise disjoint sections. -/
abbrev Mgn := Curves.pointed (genusInclusion B hZ g) (Fin n)

/-- Forgetting zero labels recovers precisely the original unmarked category. -/
def zeroEquivalence :
    StacksRepresentableCFG.EquivalenceOver (Mgn B hZ g 0).val.p
      (moduliSmoothCurvesOfGenus B hZ g).val.p :=
  ((Curves.family (genusInclusion B hZ g)).emptyEquivalence (Fin 0)
    (unpointed B hZ g).val.p).trans (unpointedEquivalence B hZ g).symm

/-- The full forgetful morphism to the small model. -/
abbrev forgetAll : Mgn B hZ g n ⟶ unpointed B hZ g :=
  Curves.forget (genusInclusion B hZ g) (Fin n)

/-- Forget only the last section, keeping the other indices in their original order. -/
abbrev forgetLast : Mgn B hZ g (n + 1) ⟶ Mgn B hZ g n :=
  Curves.forgetAlong (genusInclusion B hZ g) Fin.castSuccEmb

theorem forgetLast_forgetAll :
    forgetLast B hZ g n ≫ forgetAll B hZ g n = forgetAll B hZ g (n + 1) := rfl

theorem forgetAll_representable :
    Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ (forgetAll B hZ g n).hom :=
  Curves.forget_representable (genusInclusion B hZ g) (Fin n)

theorem forgetLast_representable :
    Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ (forgetLast B hZ g n).hom :=
  Curves.forgetAlong_representable (genusInclusion B hZ g) Fin.castSuccEmb

/-- Algebraicity of the original genus locus suffices for every number of labels. -/
theorem Mgn_isAlgebraicStack
    (h : Stack.IsAlgebraicStack.{u, w} B integerBase hZ (moduliSmoothCurvesOfGenus B hZ g).val) :
    Stack.IsAlgebraicStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  Stack.isAlgebraicStack_source_of_isRepresentableByAlgebraicSpaces B integerBase hZ
    (forgetAll B hZ g n) (forgetAll_representable B hZ g n)
    (Stack.isAlgebraicStack_of_equivalenceOver B integerBase hZ (unpointedEquivalence B hZ g) h)

/-- With zero labels the DM condition agrees with that on the original genus locus. -/
theorem zero_isDM_iff :
    Stack.IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g 0).val ↔
      Stack.IsDeligneMumfordStackUniv.{u, w} B integerBase hZ
        (moduliSmoothCurvesOfGenus B hZ g).val := by
  rw [← Stack.isDeligneMumfordStackUniv_iff_isDeligneMumfordStack]
  exact ⟨Stack.isDeligneMumfordStackUniv_of_equivalenceOver B integerBase hZ
    (zeroEquivalence B hZ g), Stack.isDeligneMumfordStackUniv_of_equivalenceOver B integerBase hZ
      (zeroEquivalence B hZ g).symm⟩

/-- A DM result with b markings implies it for every larger number of markings.
This allows one to start at three markings in genus zero or one marking in genus one. -/
theorem Mgn_isDM_of_le {b : ℕ} (hb : b ≤ n)
    (h : Stack.IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g b).val) :
    Stack.IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  dm_of_representable B integerBase hZ
    (Curves.forgetAlong (genusInclusion B hZ g) (Fin.castLEEmb hb))
    (Curves.forgetAlong_representable (genusInclusion B hZ g) (Fin.castLEEmb hb)) h

/-- Transfer the DM property from Tag 0E82, without an extra assumption on the small model. -/
theorem Mgn_isDM
    (h : Stack.IsDeligneMumfordStackUniv.{u, w} B integerBase hZ
      (moduliSmoothCurvesOfGenus B hZ g).val) :
    Stack.IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  Mgn_isDM_of_le B hZ g n (Nat.zero_le n) ((zero_isDM_iff B hZ g).mpr h)

end Nyll.ModuliOfCurves
