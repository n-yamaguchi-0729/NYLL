/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton
public import Nyll.EtaleHomotopy.Pro.Homotopy.Category
public import Nyll.EtaleHomotopy.Pro.Simplicial.Pointed
public import Nyll.EtaleHomotopy.Pro.Levelwise

/-!
# The pointed homotopy category and the pointed coskeleton tower

Pointed weak equivalences are tested after forgetting the base vertex.
The right Kan extension unit supplies a base vertex on each coskeleton,
making the ordinary positive tower a functor to pointed pro-simplicial
sets, as in the first part of Friedlander, Definition 6.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Pointed maps whose underlying maps of simplicial sets are weak equivalences. -/
def pointedWeakEquivalences : MorphismProperty PointedSSet.{u} :=
  simplicialWeakEquivalences.inverseImage (Under.forget _)

instance : pointedWeakEquivalences.{u}.IsMultiplicative :=
  inferInstanceAs ((simplicialWeakEquivalences.inverseImage
    (Under.forget (SSet.stdSimplex.{u}.obj ⦋0⦌))).IsMultiplicative)

/-- The pointed homotopy category. -/
abbrev HoPointedSSet := pointedWeakEquivalences.{u}.Localization

/-- Send a pointed simplicial set to its pointed homotopy type. -/
def pointedHomotopyType : PointedSSet.{u} ⥤ HoPointedSSet.{u} :=
  pointedWeakEquivalences.Q

instance : pointedHomotopyType.{u}.IsLocalization pointedWeakEquivalences :=
  inferInstanceAs (pointedWeakEquivalences.Q.IsLocalization pointedWeakEquivalences)

/-- A pointed weak equivalence is inverted by the localization. -/
theorem isIso_pointedHomotopyType_map {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (h : pointedWeakEquivalences f) : IsIso (pointedHomotopyType.map f) :=
  pointedWeakEquivalences.Q_inverts f h

namespace PointedSSet

variable {F : SSet.{u} ⥤ SSet.{u}}

/-- A natural map from the identity gives an endofunctor on pointed objects. -/
def withUnit (η : 𝟭 SSet.{u} ⟶ F) : PointedSSet.{u} ⥤ PointedSSet.{u} where
  obj X := Under.mk (X.hom ≫ η.app X.right)
  map {X Y} f := Under.homMk (F.map f.right) (by
    change (X.hom ≫ η.app X.right) ≫ F.map f.right = Y.hom ≫ η.app Y.right
    rw [Category.assoc, ← η.naturality, Functor.id_map, ← Category.assoc, Under.w f])
  map_id X := (Under.forget _).map_injective (F.map_id X.right)
  map_comp f g := (Under.forget _).map_injective (F.map_comp f.right g.right)

/-- The pointed unit with the induced base vertex. -/
def toWithUnit (η : 𝟭 SSet.{u} ⟶ F) : 𝟭 PointedSSet.{u} ⟶ withUnit η where
  app X := Under.homMk (η.app X.right) rfl
  naturality _ _ f := (Under.forget _).map_injective (η.naturality f.right)

end PointedSSet

namespace Coskeleton

/-- The ordinary coskeleton with basepoint induced by its unit. -/
def pointed (n : ℕ) : PointedSSet.{u} ⥤ PointedSSet.{u} :=
  PointedSSet.withUnit (unit n)

/-- The transition preserves the induced base vertex. -/
def pointedLower {m n : ℕ} (h : m ≤ n) : pointed.{u} n ⟶ pointed m where
  app X := Under.homMk (lower X.right h) (by
    change (X.hom ≫ (unit n).app X.right) ≫ lower X.right h = X.hom ≫ (unit m).app X.right
    rw [Category.assoc, unit_lower])
  naturality _ _ f := (Under.forget _).map_injective (lower_naturality f.right h)

/-- The positive tower before fibrant replacement, with stage `k` equal
to the pointed `(k + 1)`-coskeleton. -/
def pointedTower : ℕᵒᵖ ⥤ PointedSSet.{u} ⥤ PointedSSet.{u} where
  obj n := pointed (n.unop + 1)
  map f := pointedLower (Nat.succ_le_succ f.unop.le)
  map_id n := NatTrans.ext (funext fun X ↦ (Under.forget _).map_injective
    (lower_refl X.right (n.unop + 1)))
  map_comp f g := NatTrans.ext (funext fun X ↦ (Under.forget _).map_injective
    (lower_comp X.right (Nat.succ_le_succ f.unop.le) (Nat.succ_le_succ g.unop.le)).symm)

/-- The ordinary coskeleton tower regarded as a pointed pro-simplicial set. -/
def pointedPro : PointedSSet.{u} ⥤ Pro.{0, 0} PointedSSet.{u} :=
  pointedTower.flip ⋙ Pro.ofFunctor _ _

end Coskeleton

end EtaleHomotopy
