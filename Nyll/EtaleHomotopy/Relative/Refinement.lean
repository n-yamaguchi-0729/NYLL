/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.BaseChange

/-!
# Refining a relative hypercover from either side

A source refinement is composed with the structure map. A target
refinement pulls back the source. Both constructions give special
squares and keep the chosen lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  (U : RelativeHypercover x f)

section Source

variable {V : SpecialHypercover x} (a : V ⟶ U.source)

/-- A refinement of the source, leaving the target unchanged. -/
def refineSource : RelativeHypercover x f where
  source := V
  target := U.target
  map := (a.map.down.comp U.map).changeBase (Category.id_comp _)
  special := (a.special.comp U.special).changeBase (Category.id_comp _)
  w := by
    change V.lift ≫ a.map.down.app 0 trivial ≫ U.map.app 0 trivial = U.target.lift
    rw [← Category.assoc, a.w, U.w]

/-- The morphism of relative hypercovers above a refinement of the source. -/
def sourceMap : U.refineSource a ⟶ U where
  source := a
  target := 𝟙 _
  square := by
    refine ⟨fun n hn => (Category.comp_id _).symm, ?_⟩
    intro P i n hn s t v ht hv he
    obtain ⟨u, hu, he'⟩ := a.special.exists_lift s t ht
    refine ⟨u, hu, he', ?_⟩
    change u ≫ a.map.down.app n hn ≫ U.map.app n hn = v
    rw [← Category.assoc, he', he]
    exact Category.comp_id _

end Source

section Target

variable {V : SpecialHypercover (x ≫ f)} (b : V ⟶ U.target)

/-- Pull the source back along the refinement of the target. -/
def sourceOver : SpecialHypercover x where
  cover := Hypercover.fiberProduct (U := U.source.cover) (V := V.cover) (W := U.target.cover)
    U.map b.map.down b.special
  lift := pullback.lift U.source.lift V.lift (U.w.trans b.w.symm)
  over := (pullback.lift_fst_assoc _ _ _ _).trans U.source.over

/-- The projection of the pulled-back source to the old source. -/
def sourceOverMap : U.sourceOver b ⟶ U.source :=
  ⟨⟨EtaleDiagram.fiberFst U.map b.map.down⟩, EtaleDiagram.isSpecial_fiberFst _ _ b.special,
    pullback.lift_fst _ _ _⟩

/-- The pullback square is a special square. -/
theorem specialSquare_sourceOver :
    EtaleDiagram.IsSpecialSquare (U.sourceOverMap b).map.down b.map.down
      (EtaleDiagram.fiberSnd U.map b.map.down) U.map :=
  EtaleDiagram.IsSpecialSquare.of_isPullback (EtaleDiagram.isPullback_fiber _ _)

/-- A relative hypercover over the new target. -/
def refineTarget : RelativeHypercover x f where
  source := U.sourceOver b
  target := V
  map := EtaleDiagram.fiberSnd U.map b.map.down
  special := (U.specialSquare_sourceOver b).left U.special
  w := pullback.lift_snd _ _ _

/-- The morphism of relative hypercovers above a refinement of the target. -/
def targetMap : U.refineTarget b ⟶ U :=
  ⟨U.sourceOverMap b, b, U.specialSquare_sourceOver b⟩

/-- The scheme-theoretic pullback property of this morphism in each degree. -/
theorem isPullback_targetMap (n : ℕ) :
    IsPullback ((U.targetMap b).source.map.down.app n trivial)
      ((U.refineTarget b).map.app n trivial) (U.map.app n trivial) (b.map.down.app n trivial) :=
  EtaleDiagram.isPullback_fiber _ _ _ _

end Target

end EtaleHomotopy.RelativeHypercover
