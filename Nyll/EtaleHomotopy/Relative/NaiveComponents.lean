/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.NaiveRestriction
public import Nyll.EtaleHomotopy.Relative.GeometricComparison

/-!
# Components of the naive diagram

Levelwise connected components of the selected opens are exactly the
simplicial fiber over the distinguished vertex. This identification is
natural in the relative hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- The fiber inclusion is a monomorphism of simplicial sets. -/
instance PointedPair.mono_fiberFst (A : PointedPair.{u}) : Mono A.fiberFst where
  right_cancellation _ _ h := A.fiber_ext h

namespace RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) (U : RelativeHypercover x f)

/-- The inclusion lands in the fiber after taking components. -/
theorem naiveInclusion_condition :
    components.map (U.naiveInclusion t).simplicial ≫ (U.pair t).hom.right =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (U.pair t).right.hom := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact (U.mem_range_naiveOpen_iff t n.unop.len _).mp ⟨z, rfl⟩

/-- The comparison with the strict simplicial fiber. -/
def naiveComponents :
    components.obj (U.naiveDiagram t).simplicial ⟶ (U.pair t).naiveFiber.right :=
  (U.pair t).liftToFiber (components.map (U.naiveInclusion t).simplicial) _
    (U.naiveInclusion_condition t)

@[reassoc]
theorem naiveComponents_fst :
    U.naiveComponents t ≫ (U.pair t).fiberFst = components.map (U.naiveInclusion t).simplicial :=
  (U.pair t).liftToFiber_fst _ _ _

theorem naiveComponents_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((U.naiveComponents t).app n) := by
  have e := NatTrans.congr_app (U.naiveComponents_fst t) n
  constructor
  · intro a b h
    apply U.components_naiveOpen_injective t n.unop.len
    exact (ConcreteCategory.congr_hom e a).symm.trans
      ((congrArg ((U.pair t).fiberFst.app n) h).trans (ConcreteCategory.congr_hom e b))
  · intro c
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (U.pair t).fiber_condition n) c
    obtain ⟨z, hz⟩ := (U.mem_range_naiveOpen_iff t n.unop.len
      ((U.pair t).fiberFst.app n c)).mpr hc
    refine ⟨z, ?_⟩
    have hi : Function.Injective ((U.pair t).fiberFst.app n) :=
      (mono_iff_injective _).mp inferInstance
    exact hi ((ConcreteCategory.congr_hom e z).trans hz)

instance : IsIso (U.naiveComponents t) := by
  have : ∀ n, IsIso ((U.naiveComponents t).app n) :=
    fun n => (CategoryTheory.isIso_iff_bijective _).mpr (U.naiveComponents_bijective t n)
  exact NatIso.isIso_of_isIso_app _

/-- Identification of the simplicial set of components with the naive fiber. -/
def naiveComponentsIso :
    components.obj (U.naiveDiagram t).simplicial ≅ (U.pair t).naiveFiber.right :=
  asIso (U.naiveComponents t)

variable {U} {V : RelativeHypercover x f}

@[reassoc]
theorem naiveComponents_naturality (a : U ⟶ V) :
    components.map (naiveMap t a).simplicial ≫ V.naiveComponents t =
      U.naiveComponents t ≫ (PointedPair.fiberMap (pairMap t a)).right := by
  apply (V.pair t).fiber_ext
  rw [Category.assoc, naiveComponents_fst, Category.assoc, PointedPair.fiberMap_fst,
    naiveComponents_fst_assoc]
  change components.map (naiveMap t a).simplicial ≫ components.map (V.naiveInclusion t).simplicial =
    components.map (U.naiveInclusion t).simplicial ≫ components.map a.source.map.down.simplicial
  rw [← components.map_comp, ← components.map_comp]
  exact congrArg components.map (NatTrans.ext (funext fun n => naiveMap_ι t a n.unop.len))

end RelativeHypercover

end EtaleHomotopy
