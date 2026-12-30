/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Factor
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# The relative category is fibered in its target

Friedlander, *Fibrations in étale homotopy theory*, remark following
Proposition 1.4. The range projection before passing to homotopy classes
is fibered in the sense of SGA 1, VI.6.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {U W : RelativeHypercover x f} {V : SpecialHypercover (x ≫ f)} (b : V ⟶ U.target)

/-- A morphism to a base change is determined by its target map and its
composite with the projection. -/
theorem targetMap_ext {c d : W ⟶ U.refineTarget b} (h : c.target = d.target)
    (e : c ≫ U.targetMap b = d ≫ U.targetMap b) : c = d := by
  refine Hom.ext (SpecialHypercover.Hom.ext (ULift.ext (EtaleDiagram.Hom.ext ?_))) h
  funext n hn
  apply (U.isPullback_targetMap b n).hom_ext
  · exact congrArg (fun a : W ⟶ U => a.source.map.down.app n hn) e
  · rw [c.square.w, d.square.w, h]

/-- The degreewise pullback realizes a strongly Cartesian lift. -/
theorem isStronglyCartesian_targetMap :
    (targetFunctor x f).IsStronglyCartesian b (U.targetMap b) where
  toIsHomLift := IsHomLift.map (targetFunctor x f) (U.targetMap b)
  universal_property' {W} g a ha := by
    have h : g ≫ b = a.target :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (targetFunctor x f) W U (g ≫ b) a ha
    refine ⟨factor b g a h, ⟨IsHomLift.map (targetFunctor x f) (factor b g a h),
      factor_comp b g a h⟩, ?_⟩
    rintro c ⟨hc, e⟩
    have h' : g = c.target :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (targetFunctor x f) W (U.refineTarget b) g c hc
    exact targetMap_ext b h'.symm (e.trans (factor_comp b g a h).symm)

/-- The range projection of the relative category is a fibered category. -/
instance (x : T ⟶ X) (f : X ⟶ Y) : (targetFunctor x f).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun U _ b =>
    ⟨U.refineTarget b, U.targetMap b, isStronglyCartesian_targetMap b⟩

end EtaleHomotopy.RelativeHypercover
