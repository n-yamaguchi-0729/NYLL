/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Operations
public import Nyll.EtaleHomotopy.Fibration.PointedEqualizer

/-!
# Cofilteredness of noetherian hypercovers

The cofilteredness constructions in the homotopy categories use products
and homotopy equalizers. Their noetherianity suffices, independently of
any initiality assertion for the inclusion of the full subcategory.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}

/-- The homotopy category of noetherian hypercovers is cofiltered. -/
theorem SimplicialNHR.isCofiltered (hb : NoetherianLevels X) :
    IsCofiltered (SimplicialNHR X) where
  nonempty := ⟨⟨SimplicialHR.obj (SimplicialHypercover.const X),
    SimplicialHypercover.Noetherian.const hb⟩⟩
  cone_objs U V :=
    ⟨⟨SimplicialHR.obj (U.obj.as.product V.obj.as),
      SimplicialHypercover.Noetherian.product hb U.property V.property⟩,
      ObjectProperty.homMk (SimplicialHR.map (U.obj.as.fst V.obj.as)),
      ObjectProperty.homMk (SimplicialHR.map (U.obj.as.snd V.obj.as)), trivial⟩
  cone_maps U V f g := by
    obtain ⟨φ, hf⟩ := SimplicialHR.map_surjective U.obj.as V.obj.as f.hom
    obtain ⟨ψ, hg⟩ := SimplicialHR.map_surjective U.obj.as V.obj.as g.hom
    let W : SimplicialNHR X :=
      ⟨SimplicialHR.obj (SimplicialHypercover.homotopyEqualizer φ ψ),
        SimplicialHypercover.Noetherian.homotopyEqualizer hb U.property V.property φ ψ⟩
    refine ⟨W, ObjectProperty.homMk (SimplicialHR.map (SimplicialHypercover.equalizerMap φ ψ)), ?_⟩
    apply (noetherianHypercover X).ι.map_injective
    change SimplicialHR.map (SimplicialHypercover.equalizerMap φ ψ) ≫ f.hom =
      SimplicialHR.map (SimplicialHypercover.equalizerMap φ ψ) ≫ g.hom
    rw [← hf, ← hg, ← SimplicialHR.map_comp, ← SimplicialHR.map_comp]
    exact SimplicialHR.map_eq_of_homotopy
      ((SimplicialHypercover.equalizerHomotopy φ ψ).changeBase (Category.id_comp _))

/-- Pointed noetherian hypercovers up to homotopy relative to the marked lift
form a cofiltered category. -/
theorem PointedNHR.isCofiltered (hb : NoetherianLevels X) (x : T ⟶ X _⦋0⦌) :
    IsCofiltered (PointedNHR x) where
  nonempty := ⟨⟨(PointedHR.quotient x).obj
    ⟨SimplicialHypercover.const X, x, Category.comp_id _⟩,
    SimplicialHypercover.Noetherian.const hb⟩⟩
  cone_objs U V :=
    ⟨⟨(PointedHR.quotient x).obj (U.obj.as.product V.obj.as),
      SimplicialHypercover.Noetherian.product hb U.property V.property⟩,
      ObjectProperty.homMk ((PointedHR.quotient x).map (U.obj.as.fst V.obj.as)),
      ObjectProperty.homMk ((PointedHR.quotient x).map (U.obj.as.snd V.obj.as)), trivial⟩
  cone_maps U V f g := by
    obtain ⟨φ, hf⟩ := PointedHR.exists_map f.hom
    obtain ⟨ψ, hg⟩ := PointedHR.exists_map g.hom
    let W : PointedNHR x :=
      ⟨(PointedHR.quotient x).obj (PointedHypercover.homotopyEqualizer φ ψ),
        SimplicialHypercover.Noetherian.homotopyEqualizer hb U.property V.property
          φ.val.down ψ.val.down⟩
    let p := PointedHypercover.equalizerMap φ ψ
    refine ⟨W, ObjectProperty.homMk ((PointedHR.quotient x).map p), ?_⟩
    apply (noetherianPointedHypercover x).ι.map_injective
    change (PointedHR.quotient x).map p ≫ f.hom = (PointedHR.quotient x).map p ≫ g.hom
    rw [← hf, ← hg, ← (PointedHR.quotient x).map_comp, ← (PointedHR.quotient x).map_comp]
    exact CategoryTheory.Quotient.sound _ (PointedHypercover.equalizer_homotopy φ ψ)

end EtaleHomotopy
