/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Family

/-!
# Ordered markings in a cartesian family of algebraic spaces

The configuration construction is a functor on cartesian transitions.
Sections of that new family are exactly the ordered markings of the
original one. The structure morphism of each fiber remains algebraic
when the original total presheaves are separated algebraic spaces over
their respective base schemes.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory AlgebraicGeometry

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}
  (F : Family r) (ι : Type)

/-- Configurations over every object of the indexing category. -/
def configurationFunctor : D ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  obj d := (configuration (F.proj.app d) ι).toFunctor
  map g := configurationMap (F.cartesian g) ι
  map_id d := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    let t : Tuple (F.proj.app d) ι T := x.val
    refine Subtype.ext (Tuple.ext ?_ ?_)
    · have he : yoneda.map (r.map (𝟙 d)) = 𝟙 (yoneda.obj (r.obj d)) := by
        rw [r.map_id, yoneda.map_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app he T) t.base
    · exact funext fun i =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (F.total.map_id d) T) (t.coord i)
  map_comp {d e l} g k := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    let t : Tuple (F.proj.app d) ι T := x.val
    refine Subtype.ext (Tuple.ext ?_ ?_)
    · have he : yoneda.map (r.map (g ≫ k)) = yoneda.map (r.map g) ≫ yoneda.map (r.map k) := by
        rw [r.map_comp, yoneda.map_comp]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app he T) t.base
    · exact funext fun i =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (F.total.map_comp g k) T) (t.coord i)

/-- The family with fiber the configuration space. -/
def configurations : Family r where
  total := F.configurationFunctor ι
  proj :=
    { app := fun d => structureMap (F.proj.app d) ι
      naturality := fun _ _ g => (configuration_isPullback (F.cartesian g) ι).w }
  cartesian g := configuration_isPullback (F.cartesian g) ι

/-- The presheaf of ordered disjoint sections of the original family. -/
abbrev markings : Dᵒᵖ ⥤ Type u := (F.configurations ι).sections

/-- The condition on a marking is imposed on all further test schemes. -/
theorem disjoint {d : D} (s : (F.configurations ι).Section d) {i j : ι} (hij : i ≠ j)
    (W : BigFppfOver B S hS) (g : W ⟶ r.obj d)
    (he : (F.total.obj d).map g.op (s.val.val.coord i) =
      (F.total.obj d).map g.op (s.val.val.coord j)) : IsEmpty W.left.obj :=
  (mem_configuration (F.proj.app d) _).mp s.val.property i j hij _ g.op he

theorem configurations_algebraic [Finite ι]
    (hF : ∀ d, IsAlgebraicSpace B S hS (F.total.obj d))
    (hp : ∀ d, Space.IsSeparated B S hS (F.proj.app d)) (d : D) :
    IsAlgebraicSpace B S hS ((F.configurations ι).total.obj d) :=
  (configuration_open (F.proj.app d) (hF d)
    (isAlgebraicSpace_yoneda B S hS (r.obj d)) (hp d) ι).1

end Nyll.ModuliOfCurves.Spaces.Family
