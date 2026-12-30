/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableMorphismAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtaleComposition

/-!
# Representable morphisms to Deligne–Mumford stacks

A representable morphism pulls an étale scheme atlas of the target back to
an étale algebraic space atlas of the source. We refine the latter by a
scheme, working with the two-fibre product and the atlas definition of
Deligne–Mumford throughout. This allows a forgetful morphism to be used
without assuming an atlas for the pointed stack.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry AlgebraicGeometry.Stack

namespace Nyll.ModuliOfCurves

universe u w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {𝒰 𝒳 𝒴 : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)}

/-- An étale surjection from an algebraic space to an algebraic stack gives
a scheme atlas as in Tag 03YO. -/
theorem dm_of_etaleSpaceAtlas (p : 𝒰 ⟶ 𝒳)
    (h𝒳 : IsAlgebraicStack.{u, w} B S hS 𝒳.val)
    (h𝒰 : Stack.IsRepresentableByAlgebraicSpace B S hS 𝒰)
    (hp : IsRelativelyEtale B S hS p)
    (hs : HasRelativeProperty.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) p hp.1) :
    IsDeligneMumfordStack.{u, w} B S hS 𝒳.val := by
  obtain ⟨_, _, V, a, ha, hprop⟩ :=
    isDeligneMumfordStack_of_isRepresentableByAlgebraicSpace.{u, w} B S hS 𝒰 h𝒰
  let q : schemeFibredCategory B S hS V ⟶ 𝒰 := InducedBicategory.mkHom a.hom
  have hq : IsRelativelyEtale B S hS q :=
    ⟨ha, fun W y hy F hF e => (hprop W y hy F hF e).2⟩
  have hqs : HasRelativeProperty.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) q hq.1 :=
    fun W y hy F hF e => (hprop W y hy F hF e).1
  have het := isRelativelyEtale_comp B S hS q p hq hp
  have hsurj := hasRelativeProperty_comp.{u, u, u + 1, u + 1} B S hS
    (Space.surjectiveMorphismProperty B S hS) q p hq.1 hp.1 hqs hs
  exact ⟨h𝒳, 𝒳.isFiberedInGroupoids, V, q ≫ p, het.1,
    fun W y hy F hF e => ⟨hsurj W y hy F hF e, het.2 W y hy F hF e⟩⟩

/-- A morphism representable by algebraic spaces with Deligne–Mumford target
has Deligne–Mumford source. In particular, neither algebraicity of the source
nor an étale atlas for it is an input. -/
theorem dm_of_representable (j : 𝒳 ⟶ 𝒴)
    (hj : Stack.IsRepresentableByAlgebraicSpaces B S hS j.hom)
    (h𝒴 : IsDeligneMumfordStack.{u, w} B S hS 𝒴.val) :
    IsDeligneMumfordStack.{u, w} B S hS 𝒳.val := by
  have h𝒳 := isAlgebraicStack_source_of_isRepresentableByAlgebraicSpaces.{u, w} B S hS j hj h𝒴.1
  obtain ⟨_, _, U, a, ha, hprop⟩ := h𝒴
  let q : schemeFibredCategory B S hS U ⟶ 𝒴 := InducedBicategory.mkHom a.hom
  have hq : IsRelativelyEtale B S hS q :=
    ⟨ha, fun V y hy F hF e => (hprop V y hy F hF e).2⟩
  have hs : HasRelativeProperty.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) q hq.1 :=
    fun V y hy F hF e => (hprop V y hy F hF e).1
  let R : TwoCommSq j q := (twoFibreSquare q j).swap
  have hR : IsTwoFibreProduct R := isTwoFibreProduct_swap (isTwoFibreSquare q j)
  have hspace : Stack.IsRepresentableByAlgebraicSpace B S hS R.pt :=
    isRepresentableByAlgebraicSpace_twoFibreProductSquare_pt B S hS j q hj
      (isRepresentableByAlgebraicSpace_schemeFibredCategory B S hS U)
  exact dm_of_etaleSpaceAtlas B S hS R.fst h𝒳 hspace
    (isRelativelyEtale_baseChange B S hS _ _ _ q j R hR hq)
    (hasRelativeProperty_baseChange.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) _ _ _ q j R hR hq.1 hs)

end Nyll.ModuliOfCurves
