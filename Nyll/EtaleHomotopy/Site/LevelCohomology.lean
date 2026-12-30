/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedSections
public import Nyll.EtaleHomotopy.Site.Cohomology

/-!
# Ordinary small étale cohomology in the same universes

The comparison with derived sections on an ordinary scheme uses
evaluation at the terminal étale object. We work in the same coefficient
universe as for simplicial schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits CategoryTheory.Abelian Opposite

noncomputable section

variable (S : Scheme.{u})

/-- Abelian sheaves on the ordinary small étale site. -/
abbrev LevelSheaf := Sheaf S.smallEtaleTopology Ab.{u + 1}

instance : IsGrothendieckAbelian.{u + 1} (LevelSheaf S) := by
  have : EssentiallySmall.{u + 1} S.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall S.smallEtaleTopology Ab.{u + 1}

/-- The whole scheme is terminal in its small étale category. -/
def isTerminalIdentity : IsTerminal (Scheme.Etale.mk (𝟙 S)) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
      (A := U) (B := Scheme.Etale.mk (𝟙 S)) U.hom (Category.comp_id _))
    (fun U f ↦ MorphismProperty.Over.Hom.ext (P := @Etale) (Q := ⊤)
      ((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)))

/-- Sections on the terminal étale object. -/
abbrev levelSections : LevelSheaf S ⥤ Ab.{u + 1} :=
  sheafToPresheaf S.smallEtaleTopology Ab.{u + 1} ⋙
    (evaluation _ Ab.{u + 1}).obj (op (Scheme.Etale.mk (𝟙 S)))

/-- Ordinary étale cohomology of one scheme, defined by Ext. -/
abbrev levelCohomology (n : ℕ) : LevelSheaf S ⥤ Ab.{u + 1} :=
  Resolution.H S.smallEtaleTopology n

/-- The degree-zero comparison with evaluation on the whole scheme. -/
def levelCohomologyZeroIso : levelCohomology S 0 ≅ levelSections S :=
  NatIso.ofComponents (fun F ↦
    (Sheaf.H.equiv₀.{u + 1} F (isTerminalIdentity S)).toAddCommGrpIso) (by
      intro F G f
      apply ConcreteCategory.hom_ext
      exact fun x ↦ (Sheaf.H.equiv₀_naturality (isTerminalIdentity S) f x).symm)

/-- Ext cohomology is naturally isomorphic to the right derived functors
of evaluation on the terminal object. -/
def levelCohomologyIsoDerivedSections (n : ℕ) :
    levelCohomology S n ≅ (levelSections S).rightDerived n :=
  Resolution.derivedOfZero (levelCohomologyZeroIso S) n

end

end EtaleHomotopy
