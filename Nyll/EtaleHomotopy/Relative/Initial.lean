/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Equalizer
public import Nyll.EtaleHomotopy.Relative.Refinement
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Initiality of the two projections

Friedlander, *Fibrations in étale homotopy theory*, Proposition 1.4.
Each arrow to a projected stage lifts to a relative refinement. Applying
this to an equalizing arrow in the ordinary homotopy category proves
initiality in the sense suitable for inverse systems.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHR

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

/-- Every refinement of the source in the homotopy category lifts to a relative refinement. -/
theorem lift_source {U : RelativeHR x f} {V : SpecialHR x}
    (a : V ⟶ (source x f).obj U) :
    ∃ (W : RelativeHR x f) (b : W ⟶ U) (e : (source x f).obj W = V),
      (source x f).map b = eqToHom e ≫ a := by
  obtain ⟨c, rfl⟩ := SpecialHR.exists_map a
  refine ⟨(quotient x f).obj (U.as.refineSource c),
    (quotient x f).map (U.as.sourceMap c), rfl, ?_⟩
  exact (Category.id_comp _).symm

/-- Every refinement of the target in the homotopy category lifts to a relative refinement. -/
theorem lift_target {U : RelativeHR x f} {V : SpecialHR (x ≫ f)}
    (a : V ⟶ (target x f).obj U) :
    ∃ (W : RelativeHR x f) (b : W ⟶ U) (e : (target x f).obj W = V),
      (target x f).map b = eqToHom e ≫ a := by
  obtain ⟨c, rfl⟩ := SpecialHR.exists_map a
  refine ⟨(quotient x f).obj (U.as.refineTarget c),
    (quotient x f).map (U.as.targetMap c), rfl, ?_⟩
  exact (Category.id_comp _).symm

/-- The source projection is initial. -/
instance initial_source (x : T ⟶ X) (f : X ⟶ Y) : (source x f).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _
    (fun V => ⟨(quotient x f).obj (RelativeHypercover.ofSource f V.as), ⟨𝟙 V⟩⟩) ?_
  intro V U a b
  obtain ⟨W, c, h⟩ := IsCofilteredOrEmpty.cone_maps a b
  obtain ⟨R, d, e, hd⟩ := lift_source c
  refine ⟨R, d, ?_⟩
  rw [hd, Category.assoc, Category.assoc, h]

/-- The target projection is initial. -/
instance initial_target (x : T ⟶ X) (f : X ⟶ Y) : (target x f).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _
    (fun V => ⟨(quotient x f).obj (RelativeHypercover.ofTarget x f V.as), ⟨𝟙 V⟩⟩) ?_
  intro V U a b
  obtain ⟨W, c, h⟩ := IsCofilteredOrEmpty.cone_maps a b
  obtain ⟨R, d, e, hd⟩ := lift_target c
  refine ⟨R, d, ?_⟩
  rw [hd, Category.assoc, Category.assoc, h]

end EtaleHomotopy.RelativeHR
