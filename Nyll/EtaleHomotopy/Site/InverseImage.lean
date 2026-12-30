/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Cohomology
public import Nyll.EtaleHomotopy.Site.SiteExact

/-!
# Inverse image on abelian sheaves over a diagram

Use the exact inverse image functor for étale sites, with the same
coefficient universe as the cohomology of the diagram.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

variable {J : Type} [SmallCategory J] {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X)

/-- Inverse image on abelian étale sheaves. -/
abbrev inverseImage : AbelianSheaf X ⥤ AbelianSheaf Y :=
  sitePullback f Ab.{u + 1}

end

end EtaleHomotopy
