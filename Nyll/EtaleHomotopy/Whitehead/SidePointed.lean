/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderGlueMap
public import Nyll.EtaleHomotopy.Whitehead.PointedCylinder

/-!
# Pointed homotopy from an extension of the cylinder side

After a strict refinement the prescribed wall determines the entire
interval over the marked point. Thus extending the underlying side map
already gives a pointed homotopy between the prescribed refined maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open PointedSSet RelativeCylinder

variable {A B A' B' K : PointedSSet.{u}} {i : A ⟶ B} [Mono i.right]
  {i' : A' ⟶ B'} {a : A' ⟶ A} {b : B' ⟶ B}
  (s : CommSq a.right i'.right i.right b.right)
  (u v : B ⟶ K) (H : PointedSSet.Homotopy (i ≫ u) (i ≫ v))
  (G : B'.right ⊗ Δ[1] ⟶ K.right)
  (e : (side i'.right).ι ≫ G =
    mapSide s ≫ desc i.right u.right v.right H.hom.h H.hom.h₀ H.hom.h₁)

/-- An extension with the prescribed wall and ends is a pointed homotopy. -/
def homotopyOfSideExtension : PointedSSet.Homotopy (b ≫ u) (b ≫ v) := by
  have h := (extend_mapSide_iff s u.right v.right H.hom.h H.hom.h₀ H.hom.h₁ G).mp e
  exact {
    hom := {
      h := G
      h₀ := h.2.1
      h₁ := h.2.2
      rel := by
        refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact False.elim x.1.property }
    marked := marked_extend G i' (H.precomp a).marked h.1 }

include e in
theorem quotient_eq_of_sideExtension :
    quotient.map (b ≫ u) = quotient.map (b ≫ v) :=
  (homotopyOfSideExtension s u v H G e).quotient_eq

end EtaleHomotopy.Whitehead
