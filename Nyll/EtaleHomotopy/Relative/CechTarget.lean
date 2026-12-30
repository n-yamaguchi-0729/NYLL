/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Category
public import Nyll.EtaleHomotopy.Cech.Maps

/-!
# Special maps of pointed Čech nerves

An étale surjective morphism between two covers of the same scheme
induces a special map of Čech nerves. Only the map on vertices needs a
lifting argument, since all higher matching maps are isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {Y A B T : Scheme.{u}} {y : T ⟶ Y} (p : A ⟶ Y) (q : B ⟶ Y) [Etale p] [Etale q]

namespace EtaleDiagram.Cech

/-- A map of Čech nerves is special when the map of vertices over the base
is étale and surjective. -/
theorem isSpecial_map (g : A ⟶ B) [Etale g] [Surjective g] (h : g ≫ q = p ≫ 𝟙 Y) :
    (map q p g (𝟙 Y) h).IsSpecial := by
  apply Hom.isSpecial_of_lift
  intro P i n hn s t ht
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := exists_geometric_lift g (t ≫ proj q (n := 0) 0)
    let z := lift p (a ≫ p) (fun _ : Fin (0 + 1) => a) (fun _ => rfl)
    have hz : z ≫ (map q p g (𝟙 Y) h).app 0 trivial = t := by
      apply hom_ext q
      intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      rw [Category.assoc, map_app_proj]
      exact (lift_proj_assoc _ _ _ _ _ _).trans ha
    refine ⟨z, ?_, hz⟩
    have e := congrArg (· ≫ ((cech q).prior 0 trivial).matchingπ) ht
    rw [Category.assoc, Hom.matchingMap_π, Category.comp_id, Category.assoc,
      comparison_π] at e
    apply (cancel_mono ((cech p).prior 0 trivial).matchingπ).mp
    rw [Category.assoc, comparison_π, e, ← hz, Category.assoc, Hom.w, Category.comp_id]
  | succ n =>
    have := isIso_comparison q (Nat.succ_pos n)
    refine ⟨s ≫ fill p (Nat.succ_pos n), by rw [Category.assoc, fill_comparison,
      Category.comp_id], ?_⟩
    apply (cancel_mono ((cech q).comparison (n + 1) trivial)).mp
    rw [Category.assoc, Hom.comparison_naturality, Category.assoc, fill_comparison_assoc, ht]

end EtaleDiagram.Cech

namespace SpecialHypercover

open EtaleDiagram.Cech

variable [Surjective p] [Surjective q]

/-- The marked Čech hypercover attached to a pointed étale surjection. -/
def cech (a : T ⟶ A) (ha : a ≫ p = y) : SpecialHypercover y where
  cover := Hypercover.cech p
  lift := EtaleDiagram.Cech.lift p y (fun _ => a) (fun _ => ha)
  over := lift_π _ _ _ _

/-- The special pointed map of Čech hypercovers attached to a refinement. -/
def cechMap {a : T ⟶ A} {b : T ⟶ B} (ha : a ≫ p = y) (hb : b ≫ q = y)
    (g : A ⟶ B) [Etale g] [Surjective g] (h : g ≫ q = p) (e : a ≫ g = b) :
    cech p a ha ⟶ cech q b hb :=
  ⟨⟨EtaleDiagram.Cech.map q p g (𝟙 Y) (h.trans (Category.comp_id _).symm)⟩,
    isSpecial_map p q g (h.trans (Category.comp_id _).symm), by
      apply hom_ext q
      intro j
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (map_app_proj q p g (𝟙 Y) (h.trans (Category.comp_id _).symm) 0 j)).trans
          ((lift_proj_assoc p y (fun _ => a) (fun _ => ha) j g).trans
            (e.trans (lift_proj q y (fun _ => b) (fun _ => hb) j).symm)))⟩

@[reassoc]
theorem cechMap_proj {a : T ⟶ A} {b : T ⟶ B} (ha : a ≫ p = y) (hb : b ≫ q = y)
    (g : A ⟶ B) [Etale g] [Surjective g] (h : g ≫ q = p) (e : a ≫ g = b)
    (n : ℕ) (j : Fin (n + 1)) :
    (cechMap p q ha hb g h e).map.down.app n trivial ≫ proj q j = proj p j ≫ g :=
  map_app_proj q p g (𝟙 Y) (h.trans (Category.comp_id _).symm) n j

end SpecialHypercover

end EtaleHomotopy
