/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteExact
public import Nyll.EtaleHomotopy.Site.LevelCohomology
public import Nyll.EtaleHomotopy.Site.SpectralComparison

/-!
# Inverse image and pullback in ordinary étale cohomology

We use inverse image on the small étale site with the same coefficient
universe as on simplicial schemes. Evaluation of direct image on the
whole scheme gives its canonical comparison on constant sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {S T : Scheme.{u}} (f : S ⟶ T)

/-- Inverse image on abelian sheaves on the ordinary small étale site. -/
abbrev ordinaryPullback : LevelSheaf T ⥤ LevelSheaf S :=
  Functor.sheafPullbackConstruction.sheafPullback (pullbackEtale f) Ab.{u + 1} _ _

/-- The inverse and direct image adjunction on the ordinary sites. -/
def ordinaryAdjunction : ordinaryPullback f ⊣ ordinaryPushforward Ab.{u + 1} f :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (pullbackEtale f) Ab.{u + 1} _ _

instance : (ordinaryPullback f).IsLeftAdjoint := (ordinaryAdjunction f).isLeftAdjoint

instance : PreservesFiniteLimits (ordinaryPullback f) := by
  have : RepresentablyFlat (pullbackEtale f) := flat_of_preservesFiniteLimits _
  have := lan_preservesFiniteLimits_of_flat Ab.{u + 1} (pullbackEtale f)
  unfold ordinaryPullback
  infer_instance

instance : (ordinaryPullback f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ordinaryPullback f)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The whole scheme pulls back to the whole scheme. -/
def ordinaryPullbackWhole :
    (pullbackEtale f).obj (Scheme.Etale.mk (𝟙 T)) ≅ Scheme.Etale.mk (𝟙 S) :=
  IsTerminal.uniqueUpToIso
    ((isTerminalIdentity T).isTerminalObj (pullbackEtale f) _) (isTerminalIdentity S)

/-- Global sections of an ordinary direct image are global sections on the source. -/
def ordinarySectionsPushforward :
    levelSections S ≅ ordinaryPushforward Ab.{u + 1} f ⋙ levelSections T :=
  NatIso.ofComponents (fun F => F.obj.mapIso (ordinaryPullbackWhole f).op)
    (fun a => (a.hom.naturality (ordinaryPullbackWhole f).hom.op).symm)

/-- The ordinary inverse image of a constant sheaf with arbitrary abelian value. -/
def ordinaryPullbackConstant :
    constantSheaf S.smallEtaleTopology Ab.{u + 1} ≅
      constantSheaf T.smallEtaleTopology Ab.{u + 1} ⋙ ordinaryPullback f :=
  ((constantSheafAdj _ _ (isTerminalIdentity S)).ofNatIsoRight
    (ordinarySectionsPushforward f)).leftAdjointUniq
      ((constantSheafAdj _ _ (isTerminalIdentity T)).comp (ordinaryAdjunction f))

/-- The ordinary pullback map on étale cohomology with abelian coefficients. -/
def ordinaryCohomologyPullback (n : ℕ) :
    levelCohomology T n ⟶ ordinaryPullback f ⋙ levelCohomology S n where
  app F := AddCommGrpCat.ofHom (ExactTower.Comparison.transport (L := ordinaryPullback f)
    ((ordinaryPullbackConstant f).hom.app (AddCommGrpCat.of (ULift.{u + 1} ℤ))) F n)
  naturality {_ _} g := ConcreteCategory.hom_ext _ _
    (ExactTower.Comparison.transport_naturality (L := ordinaryPullback f)
      ((ordinaryPullbackConstant f).hom.app (AddCommGrpCat.of (ULift.{u + 1} ℤ))) g n)

end EtaleHomotopy
