/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SetComparison
public import Nyll.EtaleHomotopy.Comparison.SetBaseChange
public import Nyll.EtaleHomotopy.Comparison.SetSystemPullback

/-!
# Naturality of the classification of locally constant sheaves

The equivalences of Corollary 5.8 commute with inverse image along
arbitrary maps of connected locally noetherian simplicial schemes.
The corresponding map on representations is precomposition.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.SetSheaf

variable {X Y : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  [LocallyNoetherianLevels Y] [(components.obj X).IsConnected]
  [(components.obj Y).IsConnected] {f : Y ⟶ X}
  {U : SimplicialHypercover X} {V : SimplicialHypercover Y} (S : Type u)

/-- Classification at one hypercover commutes with arbitrary base change. -/
theorem classesAtEquiv_naturality (φ : V.Hom U f) (x : classesAt U S) :
    classesAtEquiv V S (classesAtPullback φ S x) =
      setSystemPullback (components.map φ.diagonal) S (classesAtEquiv U S x) := by
  obtain ⟨a, rfl⟩ := FrameAt.sheafClass_surjective U S x
  rw [classesAtEquiv_apply]
  exact (classesAtEquiv_apply V S (a.frameAtPullback φ)).trans (a.systemClass_pullback φ)

variable {P : PointFamily.{u}} {B D : P.Base}

/-- The sheaf comparison is natural for the étale type functor. -/
theorem classesEquiv_naturality [(components.obj B.obj).IsConnected]
    [(components.obj D.obj).IsConnected] (g : D ⟶ B) (x : classes B.obj S) :
    classesEquiv S D (classesPullback g S x) =
      ProSSet.setSystemPullback (etaleTypeMap g) S (classesEquiv S B x) := by
  obtain ⟨a, rfl⟩ := RigidFrame.sheafClass_surjective B S x
  rw [classesEquiv_apply]
  exact (classesEquiv_apply S D (a.rigidFramePullback g)).trans
    (Subtype.ext (a.systemClass_pullback g))

/-- For a pointed map the corresponding conjugacy class is obtained by
precomposing the representation with the induced map on the fundamental pro-group. -/
theorem classesEquivRepresentations_naturality {i : P.ι} {R T : PointedBase P i}
    [(components.obj R.right.obj).IsConnected] [(components.obj T.right.obj).IsConnected]
    (g : R ⟶ T) (x : classes T.right.obj S) :
    classesEquivRepresentations S R (classesPullback g.right S x) =
      (ProSSet.representationClassesFunctor S).map
        (ProSSet.π₁.map (PointedBase.etaleTypeMap g)).op (classesEquivRepresentations S T x) :=
  (congrArg (PointedBase.setSystemClassesEquiv R S)
    (classesEquiv_naturality S g.right x)).trans
      (PointedBase.setSystemClassesEquiv_naturality g S _)

end EtaleHomotopy.SetSheaf
