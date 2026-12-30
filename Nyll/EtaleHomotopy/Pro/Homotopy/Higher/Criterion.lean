/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Invariant
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Counit
public import Nyll.EtaleHomotopy.Pro.NaturalTransformation

/-!
# Reduction of pro-homotopy invariance to finite skeleta

A stable coskeleton calculation for geometric realizations suffices
to control homotopy groups of the derived tower. Passing to the
natural retract removes the auxiliary singular realization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u v v' u'

namespace EtaleHomotopy.Higher

open Coskeleton

private theorem isIso_map_of_retraction {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {F G : C ⥤ D} (i : F ⟶ G) (r : G ⟶ F)
    (e : i ≫ r = 𝟙 F) {X Y : C} (f : X ⟶ Y) (hf : IsIso (G.map f)) :
    IsIso (F.map f) := by
  refine ⟨i.app Y ≫ inv (G.map f) ≫ r.app X, ?_, ?_⟩
  · rw [← Category.assoc, i.naturality, Category.assoc, IsIso.hom_inv_id_assoc]
    exact NatTrans.congr_app e X
  · rw [Category.assoc, Category.assoc, ← r.naturality, IsIso.inv_hom_id_assoc]
    exact NatTrans.congr_app e Y

variable (n : ℕ) [NeZero n]

/-- Stability on the concrete pointed coskeleton units implies stability on
the derived tower after singular realization. -/
theorem stableOnSingular_of_unit
    (h : ∀ (A : PointedSSet.{u}) (k : ℕ), n ≤ k →
      IsIso ((realizedπ n).map ((pointedUnit (k + 1)).app A))) :
    StableOnSingular (homotopyπ.{u} n) n :=
  fun X k hk ↦ (NatIso.isIso_map_iff (homotopyπIso n) _).mpr
    (h (singularRealization.obj X) k.unop hk)

/-- To prove invariance of the actual homotopy pro-groups, it suffices
to check the ordinary coskeleton units in degrees at least `n + 1`. -/
theorem isIso_of_stable_units
    (h : ∀ (A : PointedSSet.{u}) (k : ℕ), n ≤ k →
      IsIso ((realizedπ n).map ((pointedUnit (k + 1)).app A)))
    {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y) (hf : proWeakEquivalences f) :
    IsIso ((homotopyProπ n).map f) := by
  have e : Pro.mapNatTrans.{w, t} (sectionπ.{u} n) ≫ Pro.mapNatTrans (retractπ n) =
      𝟙 (homotopyProπ n) := by
    change Pro.mapNatTrans (sectionπ n ≫ retractπ n) = _
    rw [section_retractπ]
    rfl
  exact isIso_map_of_retraction _ _ e f
    (isIso_singular_map_of_weakEquivalence (stableOnSingular_of_unit n h) f hf)

end EtaleHomotopy.Higher
