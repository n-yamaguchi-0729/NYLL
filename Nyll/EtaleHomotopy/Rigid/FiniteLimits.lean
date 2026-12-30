/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.LimitOver
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Étale and separated morphisms under finite limits

Isaksen, *Étale Realization on the A¹-Homotopy Theory of Schemes*,
Proposition 4.2. In the relative presentation of a map of limits the
objects are base changes of the original maps. The corresponding full
subcategory of the slice is closed under finite limits.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace EtaleHomotopy

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {J : Type w} [SmallCategory J] [FinCategory J]

namespace LimitOver

variable (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  [P.HasOfPostcompProperty P]

/-- In a slice, a finite limit of objects whose structure maps satisfy
the given property again has that property. -/
theorem prop_of_isLimit {Z : C} {F : J ⥤ Over Z} {s : Cone F} (hs : IsLimit s)
    (hp : ∀ j, P (F.obj j).hom) : P s.pt.hom := by
  let D : J ⥤ P.Over ⊤ Z := MorphismProperty.Comma.lift F hp
    (fun _ => trivial) (fun _ => trivial)
  let G := MorphismProperty.Over.forget P ⊤ Z
  let t : Cone F := G.mapCone (limit.cone D)
  have ht : IsLimit t := isLimitOfPreserves G (limit.isLimit D)
  exact (P.over_iso_iff (hs.conePointUniqueUpToIso ht)).mpr (limit D).prop

/-- Base change, composition and cancellation of a common postcomposition
imply stability of a multiplicative property under finite limits. -/
theorem isStableUnderLimitsOfShape : P.IsStableUnderLimitsOfShape J := by
  constructor
  intro U X d c hd hc p hp r hr
  exact prop_of_isLimit P (isLimit p hd hc r hr)
    (fun j => MorphismProperty.pullback_fst _ _ (hp j))

end LimitOver

open AlgebraicGeometry

variable {U X : J ⥤ Scheme.{u}} [HasLimit U] [HasLimit X]

/-- A finite limit of étale maps is étale. -/
theorem etale_limMap (p : U ⟶ X) (hp : ∀ j, Etale (p.app j)) : Etale (limMap p) := by
  have : MorphismProperty.IsStableUnderLimitsOfShape (@Etale : MorphismProperty Scheme.{u}) J :=
    LimitOver.isStableUnderLimitsOfShape _
  exact MorphismProperty.limMap (W := @Etale) p hp

/-- A finite limit of separated maps is separated. -/
theorem isSeparated_limMap (p : U ⟶ X) (hp : ∀ j, IsSeparated (p.app j)) :
    IsSeparated (limMap p) := by
  have : MorphismProperty.HasOfPostcompProperty
      (@IsSeparated : MorphismProperty Scheme.{u}) @IsSeparated :=
    MorphismProperty.HasOfPostcompProperty.of_le _ ⊤ le_top
  have : MorphismProperty.IsStableUnderLimitsOfShape
      (@IsSeparated : MorphismProperty Scheme.{u}) J :=
    LimitOver.isStableUnderLimitsOfShape _
  exact MorphismProperty.limMap (W := @IsSeparated) p hp

end EtaleHomotopy
