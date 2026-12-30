/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TargetSystem

/-!
# Pulling a relative hypercover along an index morphism

The projection to the target index is a fibered category. Its Cartesian
lifts are represented by termwise scheme-theoretic pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy.RelativeSystem

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] {D : I ⥤ SpecialHypercover (x ≫ f)}
  {i : I} (U : RelativeSystem D) (r : i ⟶ U.index)

/-- Pull the source back along the given morphism in the diagram of targets. -/
def pull : RelativeSystem D where
  index := i
  source := (U.relative.refineTarget (D.map r)).source
  map := (U.relative.refineTarget (D.map r)).map
  special := (U.relative.refineTarget (D.map r)).special
  w := (U.relative.refineTarget (D.map r)).w

/-- The canonical Cartesian projection. -/
def pullMap : U.pull r ⟶ U :=
  ⟨r, (U.relative.targetMap (D.map r)).source, (U.relative.targetMap (D.map r)).square⟩

/-- These squares are Cartesian on schemes in every dimension. -/
theorem isPullback_pullMap (n : ℕ) :
    IsPullback ((U.pullMap r).source.map.down.app n trivial) ((U.pull r).map.app n trivial)
      (U.map.app n trivial) ((D.map r).map.down.app n trivial) :=
  U.relative.isPullback_targetMap (D.map r) n

variable {U} {W : RelativeSystem D} (g : W.index ⟶ i) (a : W ⟶ U) (e : g ≫ r = a.index)

/-- The equation of target arrows obtained from a factorization in the index. -/
theorem target_factor (e : g ≫ r = a.index) :
    D.map g ≫ D.map r = (relativeMap a).target :=
  (D.map_comp g r).symm.trans (congrArg D.map e)

/-- Factor through the pullback over the given factorization of arrows. -/
def factor : W ⟶ U.pull r :=
  ⟨g, (RelativeHypercover.factor (U := U.relative) (V := D.obj i) (W := W.relative)
    (D.map r) (D.map g) (relativeMap a)
    (target_factor r g a e)).source,
    (RelativeHypercover.factor (U := U.relative) (V := D.obj i) (W := W.relative)
    (D.map r) (D.map g) (relativeMap a)
      (target_factor r g a e)).square⟩

/-- The factorization is a lift of the original arrow. -/
@[reassoc]
theorem factor_comp : factor r g a e ≫ U.pullMap r = a :=
  Hom.ext e (congrArg (fun c : W.relative ⟶ U.relative => c.source)
    (RelativeHypercover.factor_comp (U := U.relative) (V := D.obj i) (W := W.relative)
      (D.map r) (D.map g) (relativeMap a) (target_factor r g a e)))

/-- The lift is determined by the index map and its composite. -/
theorem pullMap_ext {c d : W ⟶ U.pull r} (hi : c.index = d.index)
    (h : c ≫ U.pullMap r = d ≫ U.pullMap r) : c = d := by
  refine Hom.ext hi (SpecialHypercover.Hom.ext (ULift.ext (EtaleDiagram.Hom.ext ?_)))
  funext n hn
  apply (U.isPullback_pullMap r n).hom_ext
  · exact congrArg (fun k : W ⟶ U => k.source.map.down.app n hn) h
  · rw [c.square.w, d.square.w, hi]

/-- The strict projection is strongly Cartesian over the index morphism. -/
theorem isStronglyCartesian_pullMap :
    (projection D).IsStronglyCartesian r (U.pullMap r) where
  toIsHomLift := IsHomLift.map (projection D) (U.pullMap r)
  universal_property' {W} g a ha := by
    have h : g ≫ r = a.index :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (projection D) W U (g ≫ r) a ha
    refine ⟨factor r g a h, ⟨IsHomLift.map (projection D) (factor r g a h),
      factor_comp r g a h⟩, ?_⟩
    rintro c ⟨hc, e⟩
    have h' : g = c.index :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (projection D) W (U.pull r) g c hc
    exact pullMap_ext r h'.symm (e.trans (factor_comp r g a h).symm)

/-- The category of relative hypercovers over a system of targets is fibered
over its index category. -/
instance (D : I ⥤ SpecialHypercover (x ≫ f)) : (projection D).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun U _ r =>
    ⟨U.pull r, U.pullMap r, isStronglyCartesian_pullMap r⟩

end EtaleHomotopy.RelativeSystem
