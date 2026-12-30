/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Components
public import Nyll.EtaleHomotopy.Pro.Homotopy.Pro

/-!
# Connected components of pro-homotopy types

Taking connected components levelwise factors through passage to the
pro-category of homotopy types.
-/

@[expose] public section

open CategoryTheory

universe w t u

namespace EtaleHomotopy

/-- The pro-set of components of a pro-homotopy type. -/
noncomputable def ProHoSSet.π₀ : Pro.{w, t} HoSSet.{u} ⥤ Pro.{w, t} (Type u) :=
  Pro.map homotopyπ₀

namespace ProSSet

/-- The pro-set of components is unchanged on passing to the
pro-homotopy type. -/
noncomputable def toProHoSSetπ₀Iso :
    toProHoSSet.{w, t, u} ⋙ ProHoSSet.π₀ ≅ π₀ :=
  eqToIso (Pro.map_comp simplicialHomotopyType homotopyπ₀).symm ≪≫
    Pro.mapNatIso homotopyπ₀Iso

/-- An isomorphism on pro-homotopy types induces an isomorphism of
pro-sets of components. -/
theorem isIso_π₀_map {X Y : Pro.{w, t} SSet.{u}} (f : X ⟶ Y)
    [IsIso (toProHoSSet.map f)] : IsIso (π₀.map f) := by
  rw [← NatIso.naturality_2 toProHoSSetπ₀Iso.symm f, Functor.comp_map]
  infer_instance

end ProSSet

end EtaleHomotopy
