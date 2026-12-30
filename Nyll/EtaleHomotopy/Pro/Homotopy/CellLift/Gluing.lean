/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Paths
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Copies

/-!
# Gluing the lifts of all cells of one dimension

Strict relative lifts are stable under coproducts and pushout.
Apply this to the relative skeletal filtration of a simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CellLift

variable {P Q E F : TopCat.{u}} {p : P ⟶ Q} {w : E ⟶ F} {α : P ⟶ E} {β : Q ⟶ F}

/-- Push out the left side of a strict lifting problem. -/
theorem Strict.pushout {A B C D : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D}
    {b : C ⟶ D} (H : Strict l p w α β) (hw : p ≫ β = α ≫ w) (s : IsPushout t l r b) :
    Strict r p w α β := by
  intro a k hk
  have h : l ≫ b ≫ k = (t ≫ a) ≫ p := by
    rw [← Category.assoc, ← s.w, Category.assoc, hk, Category.assoc]
  obtain ⟨c, hc, hc'⟩ := H _ _ h
  rw [Category.assoc] at hc
  refine ⟨s.desc _ _ hc.symm, s.inl_desc _ _ hc.symm, s.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, s.inl_desc, Category.assoc, ← hw, ← Category.assoc r,
      hk, Category.assoc]
  · rw [← Category.assoc, s.inr_desc, hc', Category.assoc]

open Cell

/-- Assemble strict lifts over a coproduct of copies. -/
theorem Strict.sum {A B : SSet.{u}} {i : A ⟶ B} (H : Strict (SSet.toTop.map i) p w α β)
    (J : Type u) : Strict (SSet.toTop.map (sumMap J i)) p w α β := by
  let T := SSet.toTop
  intro a k hk
  have e (j : J) : T.map (sumIn J A j) ≫ T.map (sumMap J i) =
      T.map i ≫ T.map (sumIn J B j) := by
    rw [← T.map_comp, ← T.map_comp, sumIn, sumMap, Sigma.ι_map]
  have h (j : J) : T.map i ≫ T.map (sumIn J B j) ≫ k = (T.map (sumIn J A j) ≫ a) ≫ p := by
    rw [← Category.assoc, ← e, Category.assoc, hk, Category.assoc]
  choose c hc hc' using fun j ↦ H _ _ (h j)
  let g := Cofan.IsColimit.desc (realizedIsColimit J B) c
  have hg (j : J) : T.map (sumIn J B j) ≫ g = c j :=
    Cofan.IsColimit.fac (realizedIsColimit J B) c j
  refine ⟨g, ?_, ?_⟩
  · apply (realizedIsColimit J A).hom_ext
    rintro ⟨j⟩
    change T.map (sumIn J A j) ≫ T.map (sumMap J i) ≫ g = T.map (sumIn J A j) ≫ a ≫ α
    rw [← Category.assoc, e, Category.assoc, hg, hc, Category.assoc]
  · apply (realizedIsColimit J B).hom_ext
    rintro ⟨j⟩
    change T.map (sumIn J B j) ≫ g ≫ w = T.map (sumIn J B j) ≫ k ≫ β
    rw [← Category.assoc, hg, hc', Category.assoc]

/-- Attach one relative skeleton and retain the entire homotopy in
the lift to the mapping path space. -/
theorem CanLift.attach {n : ℕ} (H : CanLift n p w α β) (hw : p ≫ β = α ≫ w)
    {A B : SSet.{u}} (i : A ⟶ B) :
    Strict (SSet.toTop.map (SSet.relativeCellComplexOfMono.r i n))
      p (Paths.start w) (α ≫ Paths.constant w) β := by
  exact (H.strict.sum (SSet.relativeCellComplexOfMono.Cell i n)).pushout
    (by rw [Category.assoc, Paths.constant_start, hw])
    ((SSet.relativeCellComplexOfMono.isPushout i n).map SSet.toTop)

end EtaleHomotopy.CellLift
