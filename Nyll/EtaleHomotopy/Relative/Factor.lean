/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Refinement
public import Nyll.EtaleHomotopy.Hypercover.PathEndpoints

/-!
# Factoring a relative morphism through a target refinement

The pullback universal property on schemes produces the map on the
sources. The corner lifting condition for the original map implies the
one for the factorization because the last square is a pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace EtaleDiagram.IsSpecialSquare

variable {A B C : EtaleDiagram X allDegrees} {D E F : EtaleDiagram Y allDegrees}
  {a : A.Hom B (𝟙 X)} {a' : B.Hom C (𝟙 X)} {c : A.Hom C (𝟙 X)}
  {b : D.Hom E (𝟙 Y)} {b' : E.Hom F (𝟙 Y)} {d : D.Hom F (𝟙 Y)}
  {p : A.Hom D f} {q : B.Hom E f} {r : C.Hom F f}

/-- Remove a termwise pullback on the right of a special square. -/
theorem cancel_pullback (h : IsSpecialSquare c d p r)
    (hp : ∀ n, IsPullback (a'.app n trivial) (q.app n trivial) (r.app n trivial) (b'.app n trivial))
    (ha : ∀ n, a.app n trivial ≫ a'.app n trivial = c.app n trivial)
    (hb : ∀ n, b.app n trivial ≫ b'.app n trivial = d.app n trivial)
    (hw : ∀ n, a.app n trivial ≫ q.app n trivial = p.app n trivial ≫ b.app n trivial) :
    IsSpecialSquare a b p q := by
  refine ⟨fun n _ => hw n, ?_⟩
  intro P i n hn s t v ht hv he
  have hm := Hom.matchingMap_triangle (a.prior n hn) (a'.prior n hn) (c.prior n hn)
    (Category.id_comp _) (fun m _ => ha m)
  obtain ⟨z, hz, hz', hz''⟩ := h.exists_lift s (t ≫ a'.app n hn) v
    (by rw [← hm, ← Category.assoc, ht, Category.assoc, Category.assoc,
      a'.comparison_naturality]) hv
    (by rw [Category.assoc, (hp n).w, ← Category.assoc, he, Category.assoc, hb])
  exact ⟨z, hz, (hp n).hom_ext (by rw [Category.assoc, ha, hz'])
    (by rw [Category.assoc, hw, ← Category.assoc, hz'', he]), hz''⟩

end EtaleDiagram.IsSpecialSquare

namespace RelativeHypercover

variable {U W : RelativeHypercover x f} {V : SpecialHypercover (x ≫ f)}
  (b : V ⟶ U.target) (g : W.target ⟶ V) (a : W ⟶ U) (h : g ≫ b = a.target)

/-- Equality of the two composites on the target simplices. -/
theorem target_app_comp (h : g ≫ b = a.target) (n : ℕ) :
    g.map.down.app n trivial ≫ b.map.down.app n trivial = a.target.map.down.app n trivial :=
  congrArg (fun k : W.target ⟶ U.target => k.map.down.app n trivial) h

/-- The map on sources into the scheme-theoretic pullback. -/
def factorMap :
    W.source.cover.Hom (U.refineTarget b).source.cover (𝟙 X) :=
  EtaleDiagram.fiberLift U.map b.map.down a.source.map.down
    ((W.map.comp g.map.down).changeBase (Category.comp_id _)) (fun n hn => by
      change a.source.map.down.app n hn ≫ U.map.app n hn =
        (W.map.app n hn ≫ g.map.down.app n hn) ≫ b.map.down.app n hn
      rw [a.square.w, Category.assoc, target_app_comp b g a h])

@[reassoc]
theorem factorMap_fst (n : ℕ) :
    (factorMap b g a h).app n trivial ≫ (U.targetMap b).source.map.down.app n trivial =
      a.source.map.down.app n trivial := by
  unfold factorMap
  erw [EtaleDiagram.fiberLift_fst]

@[reassoc]
theorem factorMap_snd (n : ℕ) :
    (factorMap b g a h).app n trivial ≫ (U.refineTarget b).map.app n trivial =
      W.map.app n trivial ≫ g.map.down.app n trivial := by
  unfold factorMap
  erw [EtaleDiagram.fiberLift_snd]
  rfl

/-- The induced corner map remains special. -/
theorem specialSquare_factorMap :
    EtaleDiagram.IsSpecialSquare (factorMap b g a h) g.map.down W.map (U.refineTarget b).map :=
  a.square.cancel_pullback (U.isPullback_targetMap b)
    (factorMap_fst b g a h) (target_app_comp b g a h) (factorMap_snd b g a h)

/-- The induced map carries the marked section to the pullback marking. -/
theorem factorMap_lift :
    W.source.lift ≫ (factorMap b g a h).app 0 trivial = (U.refineTarget b).source.lift := by
  apply (U.isPullback_targetMap b 0).hom_ext
  · rw [Category.assoc, factorMap_fst, a.source.w, (U.targetMap b).source.w]
  · rw [Category.assoc, factorMap_snd, (U.refineTarget b).w]
    change W.source.lift ≫ W.map.app 0 trivial ≫ g.map.down.app 0 trivial = V.lift
    rw [← Category.assoc, W.w, g.w]

/-- A morphism of relative hypercovers through the chosen target refinement. -/
def factor : W ⟶ U.refineTarget b :=
  ⟨⟨⟨factorMap b g a h⟩, (specialSquare_factorMap b g a h).top g.special,
    factorMap_lift b g a h⟩, g, specialSquare_factorMap b g a h⟩

theorem factor_comp : factor b g a h ≫ U.targetMap b = a :=
  Hom.ext (SpecialHypercover.Hom.ext (ULift.ext (EtaleDiagram.Hom.ext
    (funext fun n => funext fun _ => factorMap_fst b g a h n)))) h

end RelativeHypercover

end EtaleHomotopy
