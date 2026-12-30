/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Conjugacy
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pullback
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pro

/-!
# Local systems with an identification of one fiber

For the classification of local systems on a pointed inverse system
we choose a representative on one stage and an isomorphism at its
base vertex. The representation is regarded modulo conjugation.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u s

namespace EtaleHomotopy.ProSSet

variable {A : Type s} [Category.{u} A]

variable (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))

/-- Forget the marked vertex at every stage. -/
abbrev unpointed := Pro.mapObj (Under.forget (SSet.stdSimplex.{u}.obj ⦋0⦌)) P

/-- A representative of a local system and an identification of its base fiber. -/
structure FramedSystem (T : A) where
  /-- Stage of definition. -/
  index : P.I
  /-- The coefficient system at that stage. -/
  system : LocalSystem (P.diagram.obj index).right A
  /-- A specified identification of the fiber. -/
  frame : system.fiber (baseVertex (P.diagram.obj index)) ≅ T

namespace FramedSystem

variable {P} {T : A} (L : FramedSystem P T)

/-- Forget the choice of stage and identification of the fiber. -/
noncomputable def systemClass : (systems A).obj (op (unpointed P)) :=
  systemAt (unpointed P) L.index L.system

/-- The representation at the chosen stage. -/
noncomputable def representation : (π₁.obj P).diagram.obj L.index ⟶ GrpCat.of (Aut T) :=
  GrpCat.ofHom (L.system.representationAt (baseVertex (P.diagram.obj L.index)) L.frame)

/-- The conjugacy class of the corresponding representation of the
fundamental pro-group. -/
noncomputable def representationClass : RepresentationClasses (π₁.obj P) T :=
  Quotient.mk _ ((π₁.obj P).stage L.index L.representation)

/-- Pullback of a framed system to any refinement of its stage. -/
def refine {k : P.I} (a : k ⟶ L.index) : FramedSystem P T where
  index := k
  system := L.system.pullback (P.diagram.map a).right
  frame := L.system.fiberPullbackIso _ (map_baseVertex (P.diagram.map a)) ≪≫ L.frame

/-- The representation after refinement is precomposed by the transition
map of the fundamental pro-group. -/
theorem representation_refine {k : P.I} (a : k ⟶ L.index) :
    (L.refine a).representation = (π₁.obj P).diagram.map a ≫ L.representation :=
  congrArg GrpCat.ofHom (L.system.representationAt_pullback _ (map_baseVertex (P.diagram.map a))
    L.frame)

end FramedSystem

end EtaleHomotopy.ProSSet
