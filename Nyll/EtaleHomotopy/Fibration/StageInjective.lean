/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FramedClasses
public import Nyll.EtaleHomotopy.Fibration.Gauge

/-!
# Pointed frames, representations and refinement

Two pointed frames on a fixed hypercover have the same monodromy
precisely when their underlying pointed fibrations are isomorphic.
Consequently, assigning monodromy to a trivialized isomorphism class
is independent of both the representative and the normalized frame.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedFibration

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {U V : PointedHypercover x}

/-- A class trivialized by a hypercover remains trivial on every refinement. -/
theorem trivialClasses_mono (φ : V ⟶ U) : trivialClasses G U ⊆ trivialClasses G V := by
  rintro q ⟨P, h, s, hs⟩
  refine ⟨P, h, φ.val.down.diagonal.app (op ⦋0⦌) ≫ s, ?_⟩
  have e : φ.val.down.diagonal.app (op ⦋0⦌) ≫ U.cover.augmentation.app (op ⦋0⦌) =
      V.cover.augmentation.app (op ⦋0⦌) :=
    NatTrans.congr_app (φ.val.down.diagonal_augmentation.trans (Category.comp_id _)) _
  exact e ▸ hs.comp (φ.val.down.diagonal.app (op ⦋0⦌))

variable [LocallyNoetherianLevels X] [PreconnectedSpace T] [(components.obj X).IsPreconnected]
  (t : T)

/-- Equality of the two representations detects isomorphism of the pointed bundles. -/
theorem Framed.representation_eq_iff (C D : Framed G U) :
    C.representation t = D.representation t ↔ C.bundle.Isomorphic D.bundle := by
  have := U.preconnected
  unfold representation
  rw [U.baseVertex_stage]
  exact (C.frame.cocycle.representation_eq_iff D.frame.cocycle _).trans
    (C.frame.gauge_iff D.frame t)

/-- The monodromy of a pointed fibration trivial on `U`, computed in any frame. -/
def stageRepresentation (q : trivialClasses G U) :
    fundamentalGroup (baseVertex (U.stage t)) →* G :=
  ((Framed.toClass_surjective t q).choose).representation t

/-- Compute the representation with a prescribed normalized frame. -/
theorem stageRepresentation_apply (C : Framed G U) :
    stageRepresentation t C.toClass = C.representation t := by
  apply (Framed.representation_eq_iff t _ _).mpr
  exact Quotient.exact (congrArg Subtype.val
    (Framed.toClass_surjective t C.toClass).choose_spec)

/-- Monodromy is injective on the pointed isomorphism classes trivial at `U`. -/
theorem stageRepresentation_injective :
    Function.Injective (stageRepresentation (G := G) (U := U) t) := by
  intro q q' h
  obtain ⟨C, rfl⟩ := Framed.toClass_surjective t q
  obtain ⟨D, rfl⟩ := Framed.toClass_surjective t q'
  rw [stageRepresentation_apply, stageRepresentation_apply] at h
  exact Subtype.ext (Quotient.sound ((Framed.representation_eq_iff t _ _).mp h))

/-- The inclusion of the sets of trivialized classes agrees with restriction
along the induced map of fundamental groups. -/
theorem stageRepresentation_refine (φ : V ⟶ U) (q : trivialClasses G U) :
    stageRepresentation t (Set.inclusion (trivialClasses_mono φ) q) =
      (stageRepresentation t q).comp (mapFundamentalGroup (PointedHypercover.stageMap t φ).right
        (map_baseVertex (PointedHypercover.stageMap t φ))) := by
  obtain ⟨C, rfl⟩ := Framed.toClass_surjective t q
  change stageRepresentation t (C.refine φ).toClass = _
  rw [stageRepresentation_apply, stageRepresentation_apply, C.representation_refine]

end EtaleHomotopy.PointedFibration
