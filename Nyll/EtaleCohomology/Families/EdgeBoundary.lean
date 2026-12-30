/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.DirectImageBoundary

/-!
# Base change of the direct image connecting morphism

Use the same direct image boundary in the edge map and in both
directions of the base change square. The change of endpoints is
performed for arbitrary abelian sheaves on sites.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

-- The connecting maps of the delta functors are morphisms of the
-- corresponding right derived functors. Make this identification
-- while the four sites are still arbitrary. The base change map
-- carries its own choices of sheafification. Only the existence of
-- sheafification matters, so they need not be chosen in the same way.
private theorem boundary_of_delta
    {C D C' D' : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} C'] [Category.{u} D']
    {J : GrothendieckTopology C} {L : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {L' : GrothendieckTopology D'}
    (sJ : HasSheafify J Ab.{u + 1}) (sL : HasSheafify L Ab.{u + 1})
    (sJ' : HasSheafify J' Ab.{u + 1}) (sL' : HasSheafify L' Ab.{u + 1})
    [EnoughInjectives (Sheaf J Ab.{u + 1})] [EnoughInjectives (Sheaf J' Ab.{u + 1})]
    (F : Sheaf J Ab.{u + 1} ⥤ Sheaf L Ab.{u + 1})
    (G : Sheaf J' Ab.{u + 1} ⥤ Sheaf L' Ab.{u + 1})
    (P : Sheaf J Ab.{u + 1} ⥤ Sheaf J' Ab.{u + 1})
    (Q : Sheaf L Ab.{u + 1} ⥤ Sheaf L' Ab.{u + 1})
    [F.Additive] [G.Additive] [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (α :
      letI := sJ
      letI := sL
      letI := sJ'
      letI := sL'
      ∀ n : ℕ, F.rightDerived n ⋙ Q ⟶ P ⋙ G.rightDerived n)
    [HasSheafify J Ab.{u + 1}] [HasSheafify L Ab.{u + 1}]
    [HasSheafify J' Ab.{u + 1}] [HasSheafify L' Ab.{u + 1}]
    (h : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ),
      (α n).app S.X₃ ≫ (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G).δ
        (hS.map_of_exact P) n =
        Q.map ((Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).δ hS n) ≫
          (α (n + 1)).app S.X₁) :
    ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ),
      (α n).app S.X₃ ≫ derivedBoundary G (hS.map_of_exact P) n =
        Q.map (derivedBoundary F hS n) ≫ (α (n + 1)).app S.X₁ :=
  h

-- Use the finite limits of the regular category of abelian groups, as
-- in the construction of the connecting maps in the original square.
attribute [local instance high] CategoryTheory.Regular.toHasFiniteLimits
attribute [local instance high] smallEtaleAbSheaf_enoughInjectives

variable {X Y Z T : Scheme.{u}} (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
  (w : h ≫ b = e ≫ g)

/-- The base change comparison intertwines the direct image boundaries. -/
private theorem derived_square
    {S : ShortComplex (Sheaf (smallEtaleTopology X) Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ) :
    (higherBaseChangeMapAb b g h e w n).app S.X₃ ≫
        derivedBoundary (smallEtalePushforwardAb h)
          (hS.map_of_exact (smallEtalePullbackAb e)) n =
      (smallEtalePullbackAb b).map
          (derivedBoundary (smallEtalePushforwardAb g) hS n) ≫
        (higherBaseChangeMapAb b g h e w (n + 1)).app S.X₁ :=
  @boundary_of_delta X.Etale Y.Etale T.Etale Z.Etale _ _ _ _
    X.smallEtaleTopology Y.smallEtaleTopology T.smallEtaleTopology Z.smallEtaleTopology
    _ _ _ _ (smallEtaleAbSheaf_enoughInjectives X) (smallEtaleAbSheaf_enoughInjectives T)
    (smallEtalePushforwardAb g) (smallEtalePushforwardAb h)
    (smallEtalePullbackAb e) (smallEtalePullbackAb b) _ _ _ _ _
    (higherBaseChangeMapAb b g h e w)
    (instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
      X.smallEtaleTopology Ab.{u + 1})
    (instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
      Y.smallEtaleTopology Ab.{u + 1})
    (instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
      T.smallEtaleTopology Ab.{u + 1})
    (instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
      Z.smallEtaleTopology Ab.{u + 1})
    (edgeSquare_boundary b g h e w) S hS n

/-- Base change commutes with the connecting map on higher direct images. -/
theorem edgeSquare_directImageδ
    {S : ShortComplex (Sheaf (smallEtaleTopology X) Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ) :
    (higherBaseChangeMapAb b g h e w n).app S.X₃ ≫
        directImageδ h (hS.map_of_exact (smallEtalePullbackAb e)) n =
      (smallEtalePullbackAb b).map (directImageδ g hS n) ≫
        (higherBaseChangeMapAb b g h e w (n + 1)).app S.X₁ := by
  rw [← derivedBoundary_eq_directImageδ, ← derivedBoundary_eq_directImageδ]
  exact derived_square b g h e w hS n

end EtaleCohomology.Families
