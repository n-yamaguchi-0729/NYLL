/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.AdjunctionRelative
public import Nyll.EtaleHomotopy.Whitehead.AdjunctionCoskeleton

/-!
# A diagonal into a coskeleton from a relative skeletal lift

Adjunction takes the strictly commutative square on the skeleton to
a simplicial square. Its extension into the coskeleton still commutes
strictly. The relative target homotopy recovers the required second
triangle in the pointed cylinder quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton PointedSSet PointedSSet.HomotopyCategory

variable {A B X Y : PointedSSet.{u}}

/-- A lift over the relative `n`-skeleton determines a diagonal into
the `n`-coskeleton of the pointed singular realization. -/
theorem diagonal_of_skeleton (i : A ⟶ B) (j : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y)
    (n : ℕ) (c : |(SSet.skeletonOfMono i.right (n + 1) : SSet)| ⟶ |X.right|)
    (hc : SSet.toTop.map (SSet.Subcomplex.lift i.right (show SSet.Subcomplex.range i.right ≤
      SSet.skeletonOfMono i.right (n + 1) from le_sup_left)) ≫ c = SSet.toTop.map a.right)
    (d : |B.right| ⟶ |Y.right|)
    (e : SSet.toTop.map (SSet.skeletonOfMono i.right (n + 1)).ι ≫ d =
      c ≫ SSet.toTop.map j.right)
    (H : d.hom.HomotopicRel (SSet.toTop.map b.right).hom (Set.range (SSet.toTop.map i.right))) :
    ∃ m : quotient.obj B ⟶ (coskeleton n).obj (quotient.obj (singularRealization.obj X)),
      quotient.map i ≫ m =
        quotient.map (a ≫ singularUnit.app X ≫ (pointedUnit n).app _) ∧
      m ≫ (coskeleton n).map (quotient.map (singularRealization.map j)) =
        quotient.map (b ≫ singularUnit.app Y ≫ (pointedUnit n).app _) := by
  let S := SSet.skeletonOfMono i.right (n + 1)
  let t := SSet.Subcomplex.lift i.right (show SSet.Subcomplex.range i.right ≤ S from le_sup_left)
  let f := sSetTopAdj.unit.app S.toSSet ≫ TopCat.toSSet.map c
  obtain ⟨g, hg, hq⟩ := relative_singular i b d H
  have ht : t ≫ f = (a ≫ singularUnit.app X).right := by
    change t ≫ sSetTopAdj.unit.app S.toSSet ≫ TopCat.toSSet.map c =
      a.right ≫ sSetTopAdj.unit.app X.right
    erw [← Category.assoc, sSetTopAdj.unit.naturality t, sSetTopAdj.unit.naturality a.right,
      Category.assoc, Functor.comp_map, Functor.comp_map, ← TopCat.toSSet.map_comp, hc]
    rfl
  have he : S.ι ≫ g.right = f ≫ (singularRealization.map j).right := by
    erw [hg, ← Category.assoc, sSetTopAdj.unit.naturality S.ι, Category.assoc,
      Functor.comp_map, ← TopCat.toSSet.map_comp, e, TopCat.toSSet.map_comp, ← Category.assoc]
  obtain ⟨m, hm, hm'⟩ := extend_skeleton i (singularRealization.map j)
    (a ≫ singularUnit.app X) g n f ht he
  refine ⟨quotient.map m, ?_, ?_⟩
  · erw [← quotient.map_comp, hm, Category.assoc]
    rfl
  · erw [coskeleton_map, ← quotient.map_comp, hm', quotient.map_comp, hq, ← quotient.map_comp,
      Category.assoc]
    rfl

end EtaleHomotopy.Whitehead
