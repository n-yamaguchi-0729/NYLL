/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The coskeleton tower of a simplicial set

We use the right adjoint of restriction to dimensions at most `n`.
The tower in Friedlander, Definition 6.1, starts at positive indices,
so its stage `k : ℕ` below is the `(k + 1)`-coskeleton. The transitions
are characterized by their compatibility with the adjunction units.

These are the ordinary coskeleta before any fibrant replacement.
For the homotopy category the tower will instead be applied to the
singular complex of the realization. The distinction matters already
for the nerves of categories, which are always 2-coskeletal.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Coskeleton

variable {m n p : ℕ} {X Y Z : SSet.{u}}

/-- The unit of truncation followed by coskeleton. -/
abbrev unit (n : ℕ) : 𝟭 SSet.{u} ⟶ SSet.cosk n := (SSet.coskAdj n).unit

/-- The unit is invertible on all truncated simplices up to the given degree. -/
theorem unit_truncation (X : SSet.{u}) (h : m ≤ n) :
    IsIso ((SSet.truncation m).map ((unit n).app X)) := by
  have : IsIso ((SSet.truncation n).map ((unit n).app X)) :=
    isIso_of_comp_hom_eq_id _ ((SSet.coskAdj n).left_triangle_components X)
  exact inferInstanceAs (IsIso ((SSet.Truncated.trunc n m h).map
    ((SSet.truncation n).map ((unit n).app X))))

/-- In each dimension at most `n`, the unit acts bijectively. -/
theorem unit_app (X : SSet.{u}) (h : m ≤ n) :
    IsIso (((unit n).app X).app (op ⦋m⦌)) :=
  (NatTrans.isIso_iff_isIso_app _).mp (unit_truncation X (le_refl n))
    (op ⟨⦋m⦌, h⟩)

/-- Extend a map to a coskeleton along any morphism which is invertible
after truncation. -/
def extend (n : ℕ) (i : X ⟶ Y) [IsIso ((SSet.truncation n).map i)]
    (f : X ⟶ (SSet.cosk n).obj Z) : Y ⟶ (SSet.cosk n).obj Z :=
  (SSet.coskAdj n).homEquiv _ _ (inv ((SSet.truncation n).map i) ≫
    ((SSet.coskAdj n).homEquiv _ _).symm f)

/-- The extension restricts to the prescribed map. -/
@[reassoc]
theorem comp_extend (n : ℕ) (i : X ⟶ Y) [IsIso ((SSet.truncation n).map i)]
    (f : X ⟶ (SSet.cosk n).obj Z) : i ≫ extend n i f = f := by
  unfold extend
  rw [← (SSet.coskAdj n).homEquiv_naturality_left, IsIso.hom_inv_id_assoc,
    Equiv.apply_symm_apply]

/-- Maps to a coskeleton can be compared after restriction to a map
which is invertible after truncation. -/
theorem hom_ext (n : ℕ) (i : X ⟶ Y) [IsIso ((SSet.truncation n).map i)]
    {f g : Y ⟶ (SSet.cosk n).obj Z} (h : i ≫ f = i ≫ g) : f = g := by
  apply ((SSet.coskAdj n).homEquiv _ _).symm.injective
  apply (cancel_epi ((SSet.truncation n).map i)).mp
  rw [← (SSet.coskAdj n).homEquiv_naturality_left_symm,
    ← (SSet.coskAdj n).homEquiv_naturality_left_symm, h]

/-- The transition to a smaller coskeleton. -/
def lower (X : SSet.{u}) (h : m ≤ n) : (SSet.cosk n).obj X ⟶ (SSet.cosk m).obj X := by
  have := unit_truncation X h
  exact extend m ((unit n).app X) ((unit m).app X)

/-- The two projections to the smaller coskeleton agree. -/
@[reassoc]
theorem unit_lower (X : SSet.{u}) (h : m ≤ n) :
    (unit n).app X ≫ lower X h = (unit m).app X := by
  have := unit_truncation X h
  exact comp_extend _ _ _

/-- The coskeleton transition is natural in simplicial maps. -/
@[reassoc]
theorem lower_naturality (f : X ⟶ Y) (h : m ≤ n) :
    (SSet.cosk n).map f ≫ lower Y h = lower X h ≫ (SSet.cosk m).map f := by
  have := unit_truncation X h
  apply hom_ext m ((unit n).app X)
  rw [← Category.assoc, ← (unit n).naturality, Category.assoc, unit_lower, unit_lower_assoc X h,
    (unit m).naturality]

/-- The transition at equal levels is the identity. -/
theorem lower_refl (X : SSet.{u}) (n : ℕ) : lower X (le_refl n) = 𝟙 _ := by
  have := unit_truncation X (le_refl n)
  apply hom_ext n ((unit n).app X)
  rw [unit_lower, Category.comp_id]

/-- The transition between levels is independent of intermediate levels. -/
@[reassoc]
theorem lower_comp (X : SSet.{u}) (h : m ≤ n) (k : p ≤ m) :
    lower X h ≫ lower X k = lower X (k.trans h) := by
  have := unit_truncation X (k.trans h)
  apply hom_ext p ((unit n).app X)
  rw [unit_lower_assoc X h, unit_lower, unit_lower]

/-- Positive coskeleta as a tower of endofunctors. -/
def tower : ℕᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u} where
  obj n := SSet.cosk (n.unop + 1)
  map f :=
    { app := fun X ↦ lower X (Nat.succ_le_succ f.unop.le)
      naturality := fun _ _ g ↦ lower_naturality g _ }
  map_id n := NatTrans.ext (funext fun X ↦ lower_refl X (n.unop + 1))
  map_comp f g := NatTrans.ext (funext fun X ↦
    (lower_comp X (Nat.succ_le_succ f.unop.le) (Nat.succ_le_succ g.unop.le)).symm)

end EtaleHomotopy.Coskeleton
