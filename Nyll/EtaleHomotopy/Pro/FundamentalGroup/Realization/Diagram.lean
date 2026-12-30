/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.VanKampen
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Colimit

/-!
# Colimit comparison for transport

The descent of changes of frame is automatic in any colimit of
comparisons. For transport itself one needs compatible lifts on the
individual stages. The compatibility will be arranged by relative
lifting along a skeletal filtration.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe t w u

namespace EtaleHomotopy.EdgeCocycle.Comparison

variable {J : Type t} [Category.{w} J]
  {F F' : J ⥤ SSet.{u}} {s : Cocone F} {s' : Cocone F'} {G : Type u} [Group G]

/-- A choice of lift at one stage of a natural transformation. -/
structure Lift (φ : F ⟶ F') (c : EdgeCocycle G s.pt) (i : J) where
  /-- Transport on the new stage. -/
  d : EdgeCocycle G (F'.obj i)
  /-- The local change of frame. -/
  a : (F.obj i) _⦋0⦌ → G
  /-- The transport restricts to the original one up to this change of frame. -/
  intertwines : (c.pullback (s.ι.app i)).Intertwines (d.pullback (φ.app i)) a

/-- Compatible choices of lifts on all stages are sufficient for a comparison
on the colimit. -/
theorem of_colimit [HasColimitsOfShape J (Type u)] (hs : IsColimit s)
    (hs' : IsColimit s') (φ : F ⟶ F') (q : s.pt ⟶ s'.pt)
    (w : ∀ i, s.ι.app i ≫ q = φ.app i ≫ s'.ι.app i)
    (h : ∀ i, Comparison G (φ.app i))
    (hl : ∀ c : EdgeCocycle G s.pt, ∃ L : ∀ i, Lift (s := s) φ c i,
      ∀ ⦃i j⦄ (f : i ⟶ j), (L j).d.pullback (F'.map f) = (L i).d ∧
        restrictLabel 0 (F.map f) (L j).a = (L i).a) :
    Comparison G q where
  lift c := by
    obtain ⟨L, hL⟩ := hl c
    obtain ⟨d, hd⟩ := glue_cocycles hs' (fun i ↦ (L i).d) (fun _ _ f ↦ (hL f).1)
    obtain ⟨a, ha⟩ := glue_labels hs (n := 0) (fun i ↦ (L i).a) (fun _ _ f ↦ (hL f).2)
    refine ⟨d, a, intertwines_of_stages hs ?_⟩
    intro i
    rw [← pullback_comp, w, pullback_comp, hd, ha]
    exact (L i).intertwines
  descend c d a ha := by
    have e := fun i ↦ (h i).descendSquare (w i) ha
    choose u hu using fun i ↦ (e i).exists
    have eu : ∀ ⦃i j⦄ (f : i ⟶ j), restrictLabel 0 (F'.map f) (u j) = u i := by
      intro i j f
      refine (e i).unique ⟨?_, ?_⟩ (hu i)
      · have hj := (hu j).1.pullback (F'.map f)
        rw [← pullback_comp, ← pullback_comp, s'.w] at hj
        exact hj
      · rw [← restrictLabel_square (φ.naturality f), (hu j).2]
        exact congrArg (fun z ↦ restrictLabel 0 z a) (s.w f)
    obtain ⟨b, hb⟩ := glue_labels hs' (n := 0) u eu
    refine ⟨b, ⟨intertwines_of_stages hs' ?_, labels_ext hs ?_⟩, fun z hz ↦ labels_ext hs' ?_⟩
    · intro i
      rw [hb]
      exact (hu i).1
    · intro i
      change restrictLabel 0 (s.ι.app i) (restrictLabel 0 q b) = _
      rw [restrictLabel_square (w i), hb, (hu i).2]
    · intro i
      rw [hb]
      exact (e i).unique ⟨hz.1.pullback _, (restrictLabel_square (w i) z).symm.trans
        (congrArg (restrictLabel 0 _) hz.2)⟩ (hu i)

end EtaleHomotopy.EdgeCocycle.Comparison
