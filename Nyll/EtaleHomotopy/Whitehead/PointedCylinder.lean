/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CylinderLift

/-!
# Endpoints of a cylinder fixed at the chosen vertex

An extended homotopy along a pointed map automatically stays fixed
at the marked vertex when it does so before extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open PointedSSet

variable {A B K : PointedSSet.{u}} (G : B.right ⊗ Δ[1] ⟶ K.right)
  (e : B.hom ▷ Δ[1] ≫ G = fst Δ[0] Δ[1] ≫ K.hom)

/-- Endpoint as a pointed map. -/
def pointedEndpoint (e : B.hom ▷ Δ[1] ≫ G = fst Δ[0] Δ[1] ≫ K.hom) (j : Fin 2) : B ⟶ K :=
  Under.homMk (endpoint B.right j ≫ G) (by
    rw [← endpoint_comp_assoc B.hom j, e, endpoint, lift_fst_assoc, Category.id_comp])

theorem endpoint_quotient_eq (j k : Fin 2) :
    quotient.map (pointedEndpoint (B := B) (K := K) G e j) =
      quotient.map (pointedEndpoint (B := B) (K := K) G e k) := by
  have H : PointedSSet.Homotopy (pointedEndpoint (B := B) (K := K) G e 1)
      (pointedEndpoint (B := B) (K := K) G e 0) :=
    { hom :=
        { h := G
          h₀ := by rw [← endpoint_one]; rfl
          h₁ := by rw [← endpoint_zero]; rfl
          rel := by
            refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            exact False.elim x.1.property }
      marked := e }
  rcases show j = 0 ∨ j = 1 from by omega with rfl | rfl <;>
    rcases show k = 0 ∨ k = 1 from by omega with rfl | rfl
  · rfl
  · exact H.quotient_eq.symm
  · exact H.quotient_eq
  · rfl

variable (i : A ⟶ B)

theorem marked_extend {H : A.right ⊗ Δ[1] ⟶ K.right}
    (h : A.hom ▷ Δ[1] ≫ H = fst Δ[0] Δ[1] ≫ K.hom)
    (r : i.right ▷ Δ[1] ≫ G = H) :
    B.hom ▷ Δ[1] ≫ G = fst Δ[0] Δ[1] ≫ K.hom := by
  rw [← Under.w i, comp_whiskerRight, Category.assoc, r, h]

end EtaleHomotopy.Whitehead
