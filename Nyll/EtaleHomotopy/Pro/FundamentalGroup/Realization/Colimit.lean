/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gluing

/-!
# Gluing cocycles along arbitrary simplicial colimits

Labels on vertices, edges and triangles are computed pointwise.
This gives gluing both for multiplicative transport and for changes
of frame on any diagram of simplicial sets.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe t w u

namespace EtaleHomotopy.EdgeCocycle

variable {J : Type t} [Category.{w} J] [HasColimitsOfShape J (Type u)]
  {F : J ⥤ SSet.{u}} {s : Cocone F} {G : Type u} [Group G]

/-- Every simplex in the colimit is represented at some stage. -/
theorem exists_stage (hs : IsColimit s) {n : ℕ} (x : s.pt _⦋n⦌) :
    ∃ i, ∃ y : (F.obj i) _⦋n⦌, (s.ι.app i).app (op ⦋n⦌) y = x :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) hs) x

/-- Vertex labels on a colimit are detected by their restrictions. -/
theorem labels_ext (hs : IsColimit s) {M : Type u} {a b : s.pt _⦋0⦌ → M}
    (h : ∀ i, restrictLabel 0 (s.ι.app i) a = restrictLabel 0 (s.ι.app i) b) : a = b := by
  funext x
  obtain ⟨i, y, rfl⟩ := exists_stage hs x
  exact congrFun (h i) y

/-- Compatible families of labels on simplices of given dimension descend. -/
theorem glue_labels (hs : IsColimit s) {n : ℕ} {M : Type u}
    (a : ∀ i, (F.obj i) _⦋n⦌ → M)
    (w : ∀ ⦃i j⦄ (f : i ⟶ j), restrictLabel n (F.map f) (a j) = a i) :
    ∃ b : s.pt _⦋n⦌ → M, ∀ i, restrictLabel n (s.ι.app i) b = a i := by
  let E := (evaluation _ (Type u)).obj (op ⦋n⦌)
  let c : Cocone (F ⋙ E) :=
    ⟨M, ⟨fun i ↦ TypeCat.ofHom (a i), fun i j f ↦
      ConcreteCategory.hom_ext _ _ (congrFun (w f))⟩⟩
  let h := isColimitOfPreserves E hs
  exact ⟨h.desc c, fun i ↦ funext (ConcreteCategory.congr_hom (h.fac c i))⟩

/-- Compatible families of edge cocycles descend to the colimit. -/
theorem glue_cocycles (hs : IsColimit s) (d : ∀ i, EdgeCocycle G (F.obj i))
    (w : ∀ ⦃i j⦄ (f : i ⟶ j), (d j).pullback (F.map f) = d i) :
    ∃ p : EdgeCocycle G s.pt, ∀ i, p.pullback (s.ι.app i) = d i := by
  obtain ⟨z, ez⟩ := glue_labels hs (n := 1) (fun i ↦ (d i).c)
    (fun _ _ f ↦ congrArg c (w f))
  refine ⟨⟨z, ?_⟩, fun i ↦ EdgeCocycle.ext (ez i)⟩
  intro t
  obtain ⟨i, y, rfl⟩ := exists_stage hs t
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
  change restrictLabel 1 (s.ι.app i) z _ =
    restrictLabel 1 (s.ι.app i) z _ * restrictLabel 1 (s.ι.app i) z _
  rw [ez]
  exact (d i).cocycle y

/-- A change of frame can be verified on the individual stages. -/
theorem intertwines_of_stages (hs : IsColimit s) {c d : EdgeCocycle G s.pt}
    {a : s.pt _⦋0⦌ → G}
    (h : ∀ i, (c.pullback (s.ι.app i)).Intertwines (d.pullback (s.ι.app i))
      (restrictLabel 0 (s.ι.app i) a)) : c.Intertwines d a := by
  intro e
  obtain ⟨i, x, rfl⟩ := exists_stage hs e
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
  exact h i x

end EtaleHomotopy.EdgeCocycle
