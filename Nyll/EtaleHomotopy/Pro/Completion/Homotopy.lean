/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton
public import Nyll.EtaleHomotopy.Pro.Homotopy.Realization
public import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Homotopy invariance of the derived coskeleton

An ordinary coskeleton carries simplicial homotopies to simplicial
homotopies. Its value on the singular complex of a space therefore
preserves homotopy equivalences of spaces. This gives invariance
under weak equivalences for the tower applied to the singular complex
of the realization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory ContinuousMap
open scoped Simplicial

universe u

namespace EtaleHomotopy.Coskeleton

variable {X Y : SSet.{u}} (n : ℕ)

/-- The unit times the standard interval is still invertible after truncation. -/
theorem cylinder_truncation (X : SSet.{u}) :
    IsIso ((SSet.truncation n).map ((unit n).app X ▷ Δ[1])) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨m⟩, hm⟩⟩
  have := unit_app X (show m ≤ n from hm)
  exact inferInstanceAs (IsIso (((unit n).app X).app (op ⦋m⦌) ▷ (Δ[1] : SSet.{u}) _⦋m⦌))

/-- Extend a cylinder homotopy to the coskeleton. -/
def homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy ((SSet.cosk n).map f) ((SSet.cosk n).map g) := by
  have := unit_truncation X (le_refl n)
  have := cylinder_truncation n X
  refine { h := extend n ((unit n).app X ▷ Δ[1]) (H.h ≫ (unit n).app Y)
           h₀ := ?_
           h₁ := ?_
           rel := ?_ }
  · apply hom_ext n ((unit n).app X)
    rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, comp_extend,
      ← Category.assoc, H.h₀]
    exact (unit n).naturality f
  · apply hom_ext n ((unit n).app X)
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, comp_extend,
      ← Category.assoc, H.h₁]
    exact (unit n).naturality g
  · refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

/-- Applying the coskeleton to the singular complex preserves homotopy
equivalences of spaces. -/
theorem weakEquivalence_of_homotopyEquiv {A B : TopCat.{u}} (f : A ⟶ B)
    (e : A ≃ₕ B) (h : e.toFun = f.hom) :
    simplicialWeakEquivalences ((SSet.cosk n).map (TopCat.toSSet.map f)) := by
  let g : B ⟶ A := TopCat.ofHom e.invFun
  have h₁ : Nonempty (TopCat.Homotopy (f ≫ g) (𝟙 A)) := by
    change (e.invFun.comp f.hom).Homotopic (ContinuousMap.id A)
    rw [← h]
    exact e.left_inv
  have h₂ : Nonempty (TopCat.Homotopy (g ≫ f) (𝟙 B)) := by
    change (f.hom.comp e.invFun).Homotopic (ContinuousMap.id B)
    rw [← h]
    exact e.right_inv
  let F := TopCat.toSSet ⋙ SSet.cosk n ⋙ SSet.toTop
  refine ⟨⟨(F.map f).hom, (F.map g).hom, ?_, ?_⟩, rfl⟩
  · have k : TopCat.Homotopy (F.map (f ≫ g)) (F.map (𝟙 A)) :=
      realizeSimplicialHomotopy (homotopy n h₁.some.toSSet)
    rw [F.map_comp, F.map_id] at k
    exact ⟨k⟩
  · have k : TopCat.Homotopy (F.map (g ≫ f)) (F.map (𝟙 B)) :=
      realizeSimplicialHomotopy (homotopy n h₂.some.toSSet)
    rw [F.map_comp, F.map_id] at k
    exact ⟨k⟩

/-- The derived coskeleton sends weak equivalences to weak equivalences. -/
theorem weakEquivalence {f : X ⟶ Y} (hf : simplicialWeakEquivalences f) :
    simplicialWeakEquivalences
      ((SSet.cosk n).map (TopCat.toSSet.map (SSet.toTop.map f))) := by
  obtain ⟨e, h⟩ := hf
  exact weakEquivalence_of_homotopyEquiv n _ e h

end EtaleHomotopy.Coskeleton
