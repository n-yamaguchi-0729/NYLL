/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.TowerComparison

/-!
# Comparison of two realizations of an augmented system

A natural comparison of the realizing functors supplies maps of all
the resolution terms compatible with the differentials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

namespace ExactTower

namespace Comparison

noncomputable section

variable {A B T : Type*} [Category* A] [Category* B] [Category* T]
  [Abelian A] [Abelian B] {P : ExactTower A} {Q : ExactTower B} {L : A ⥤ B}
  {F : T ⥤ A} {G : T ⥤ B} (α : G ≅ F ⋙ L)
  (V : ℕ → T) (d : ∀ p, V (p + 1) ⟶ V p)
  (e : ∀ p, F.obj (V p) ≅ P.obj p) (e' : ∀ p, G.obj (V p) ≅ Q.obj p)
  (h : ∀ p, F.map (d p) ≫ (e p).hom = (e (p + 1)).hom ≫ P.d p)
  (h' : ∀ p, G.map (d p) ≫ (e' p).hom = (e' (p + 1)).hom ≫ Q.d p)

/-- Compare towers coming from different realizations of a common system. -/
def ofSystem : Comparison P Q L where
  app p := (e' p).inv ≫ α.hom.app (V p) ≫ L.map (e p).hom
  comm p := by
    have hα : G.map (d p) ≫ α.hom.app (V p) =
        α.hom.app (V (p + 1)) ≫ L.map (F.map (d p)) :=
      α.hom.naturality (d p)
    rw [← cancel_epi (e' (p + 1)).hom, ← Category.assoc, ← h' p]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hα, Category.assoc, ← L.map_comp, h p, L.map_comp]

end

end Comparison

end ExactTower

end EtaleHomotopy
