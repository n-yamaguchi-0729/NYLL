/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteAdjunction
public import Nyll.EtaleHomotopy.Site.Whole

/-!
# Base change preserves whole levels

The whole level in the target pulls back to the whole corresponding
level in the source. This identifies sections of the direct image
level by level, compatibly with every index map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {ι : Type} [SmallCategory ι]

open CategoryTheory.Limits

noncomputable section

namespace EtaleOpen

variable {X : ι ⥤ Scheme.{u}} {U V : EtaleOpen X}

/-- A morphism in the étale category is invertible if both its
index and scheme map are invertible. -/
theorem isIso_of_isIso (g : U ⟶ V) [IsIso g.base] [IsIso g.left] : IsIso g := by
  let h : V ⟶ U := ⟨inv g.base, inv g.left, by
    rw [← cancel_epi g.left, IsIso.hom_inv_id_assoc,
      ← Category.assoc, g.w, Category.assoc, ← X.map_comp, IsIso.hom_inv_id,
      X.map_id, Category.comp_id]⟩
  exact ⟨h, hom_ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _),
    hom_ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)⟩

/-- Two arrows into a whole level are equal whenever they
have the same index map. -/
theorem whole_ext {n : ι} {g h : U ⟶ (whole X).obj n}
    (e : g.base = h.base) : g = h :=
  (toWhole_eq g).symm.trans ((congrArg U.toWhole e).trans (toWhole_eq h))

end EtaleOpen

open EtaleOpen

variable {X Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X)

/-- The map from the pullback of a whole level to the corresponding
whole level. -/
def siteMapWholeHom : whole X ⋙ siteMap f ⟶ whole Y where
  app n := ((siteMap f).obj ((whole X).obj n)).toWhole (𝟙 n)
  naturality {_ _} α := whole_ext ((Category.comp_id α).trans (Category.id_comp α).symm)

instance (n : ι) : IsIso ((siteMapWholeHom f).app n) := by
  have : IsIso ((siteMapWholeHom f).app n).base := inferInstanceAs (IsIso (𝟙 n))
  have : IsIso ((siteMapWholeHom f).app n).left :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (X.obj n)) (f.app n) ≫ Y.map (𝟙 n)))
  exact isIso_of_isIso _

/-- The natural comparison isomorphism for the whole levels. -/
def siteMapWhole : whole X ⋙ siteMap f ≅ whole Y :=
  NatIso.ofComponents (fun n ↦ asIso ((siteMapWholeHom f).app n))
    (fun g ↦ (siteMapWholeHom f).naturality g)

end

end EtaleHomotopy
