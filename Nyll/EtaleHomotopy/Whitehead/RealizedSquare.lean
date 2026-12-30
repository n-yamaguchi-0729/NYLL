/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationComponents
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Functor
public import Nyll.EtaleHomotopy.Whitehead.ModelDiagonal

/-!
# Realization of connected models and their strict squares

The zeroth homotopy set of the realization is a singleton. This lets
us use the marked point in cell lifting problems with varying vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead

theorem pathConnected_realization (X : PointedSSet.{u}) [X.right.IsPreconnected] :
    PathConnectedSpace |X.right| := by
  let e : ZerothHomotopy |X.right| ≃ X.right.π₀ :=
    TopCat.zerothHomotopyEquiv.trans
      (asIso (SSet.π₀Functor.map (sSetTopAdj.unit.app X.right))).toEquiv.symm
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (Higher.point X)⟩, e.injective.subsingleton⟩

namespace Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {s r : Stage f}

/-- The graph inclusion after realization. -/
abbrev inclusion (r : Stage f) : |r.X.right| ⟶ |r.B.right| := SSet.toTop.map r.inc.right

namespace Refinement

/-- Realization of the transition on the left. -/
abbrev source (d : Refinement s r) : |s.X.right| ⟶ |r.X.right| := SSet.toTop.map d.src.right

/-- Realization of the transition on the right. -/
abbrev target (d : Refinement s r) : |s.B.right| ⟶ |r.B.right| := SSet.toTop.map d.tgt.right

@[reassoc]
theorem realize (d : Refinement s r) :
    s.inclusion ≫ d.target = d.source ≫ r.inclusion := by
  dsimp only [inclusion, source, target]
  rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp]
  exact congrArg SSet.toTop.map (congrArg forgetPointedSSet.map d.strict)

variable {b : Stage f} (p : Refinement b s) (q : Refinement s r)

theorem comp_source : (p.comp q).source = p.source ≫ q.source :=
  SSet.toTop.map_comp p.src.right q.src.right

theorem comp_target : (p.comp q).target = p.target ≫ q.target :=
  SSet.toTop.map_comp p.tgt.right q.tgt.right

end Refinement

end Stage

end EtaleHomotopy.Whitehead
