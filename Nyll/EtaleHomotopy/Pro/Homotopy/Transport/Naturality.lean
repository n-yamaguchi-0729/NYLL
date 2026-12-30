/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.LocalSystem

/-!
# Naturality of the higher homotopy local system

A continuous map acts on the coefficient groups by postcomposition.
Transport commutes with this action, so the pointwise homomorphisms
form a natural transformation over the induced fundamental functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory FundamentalGroupoid

universe u

namespace EtaleHomotopy.Higher

open Collar

variable (n : ℕ) [Nontrivial (Fin n)] {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The morphism of higher homotopy local systems induced by a continuous map. -/
def localAction (f : C(X, Y)) :
    localSystem n X ⟶ FundamentalGroupoid.map f ⋙ localSystem n Y where
  app x := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (Higher.map (Fin n) f (x := x.as) rfl))
  naturality := by
    rintro x y ⟨r⟩
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
      congrArg Additive.ofMul (transport_map (Fin n) r f rfl rfl
        (r.map f.continuous) (fun _ ↦ rfl) (Additive.toMul a)).symm)

/-- Evaluation at one point is the ordinary map of homotopy groups. -/
theorem localAction_apply (f : C(X, Y)) (x : X) (a : HomotopyGroup (Fin n) X x) :
    (localAction n f).app (FundamentalGroupoid.mk x) (Additive.ofMul a) =
      Additive.ofMul (Higher.map (Fin n) f (x := x) rfl a) := rfl

theorem localAction_id (x : FundamentalGroupoid X) :
    (localAction n (.id X)).app x = 𝟙 ((localSystem n X).obj x) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep (Additive.toMul a)
  rfl

theorem localAction_comp (f : C(X, Y)) (g : C(Y, Z)) (x : FundamentalGroupoid X) :
    (localAction n (g.comp f)).app x =
      (localAction n f).app x ≫ (localAction n g).app ((FundamentalGroupoid.map f).obj x) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep (Additive.toMul a)
  rfl

end EtaleHomotopy.Higher
