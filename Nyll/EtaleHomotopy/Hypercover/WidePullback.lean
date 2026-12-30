/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Relative
public import Nyll.EtaleHomotopy.Rigid.FiniteLimits

/-!
# Finite wide pullbacks of étale maps

Finite products in the small étale site can be computed as wide pullbacks
of schemes. Surjectivity of the structure maps is preserved.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Wide

variable {J : Type} [Finite J] {X : Scheme.{u}} {U : J → Scheme.{u}}
  (p : ∀ j, U j ⟶ X)

/-- A wide pullback, regarded as a product cone in the slice. -/
def fan : Fan (fun j => Over.mk (p j)) :=
  Fan.mk (Over.mk (WidePullback.base p))
    (fun j => Over.homMk (WidePullback.π p j) (WidePullback.π_arrow p j))

/-- The product cone of a wide pullback is limiting. -/
def isLimitFan : IsLimit (fan p) :=
  Fan.IsLimit.mk _
    (fun c => Over.homMk
      (WidePullback.lift c.pt.hom (fun j => (c.proj j).left) (fun j => Over.w (c.proj j)))
      (WidePullback.lift_base _ _ _ _))
    (fun c j => Over.OverMorphism.ext (WidePullback.lift_π _ _ _ _ _))
    (fun c m h => by
      apply Over.OverMorphism.ext
      refine WidePullback.hom_ext p _ _ (fun j => ?_) ?_
      · exact (congrArg Over.Hom.left (h j)).trans
          (WidePullback.lift_π p c.pt.hom (fun k => (c.proj k).left)
            (fun k => Over.w (c.proj k)) j).symm
      · exact (Over.w m).trans (WidePullback.lift_base _ _ _ _).symm)

/-- The finite wide pullback of étale schemes is étale over the base. -/
theorem etale_base (h : ∀ j, Etale (p j)) : Etale (WidePullback.base p) := by
  let _ := Fintype.ofFinite J
  exact LimitOver.prop_of_isLimit (@Etale : MorphismProperty Scheme.{u})
    (isLimitFan p) (fun j => h j.as)

/-- A finite family of étale surjections has surjective fiber product. -/
theorem surjective_base (h : ∀ j, Etale (p j)) (hs : ∀ j, Surjective (p j)) :
    Surjective (WidePullback.base p) := by
  apply surjective_of_geometric_lift
  intro P i x
  choose t ht using fun j => exists_geometric_lift (p j) x
  exact ⟨WidePullback.lift x t ht, WidePullback.lift_base p x t ht⟩

end Wide

end EtaleHomotopy
