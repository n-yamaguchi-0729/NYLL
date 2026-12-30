/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Extra
public import Nyll.ModuliOfCurves.Stacks.Reindex

/-!
# Marked sections as morphisms of the big site

Each label defines a morphism from the represented base into the total
presheaf. These morphisms commute with every arrow of the category of
marked objects, and are pairwise distinct over a nonempty base.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory AlgebraicGeometry Markings

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}
  (F : Family r) {ι : Type} (x : El (F.markings ι))

/-- The morphism of presheaves attached to one marked section. -/
def labelMap (i : ι) : yoneda.obj (r.obj x.base) ⟶ F.total.obj x.base :=
  yonedaEquiv.symm (F.coordinate x.fiber.as i).val

theorem labelMap_proj (i : ι) : F.labelMap x i ≫ F.proj.app x.base = 𝟙 _ := by
  apply yonedaEquiv.injective
  rw [labelMap, yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (F.coordinate x.fiber.as i).property

theorem labelMap_injective (hx : Nonempty (r.obj x.base).left.obj) :
    Function.Injective (F.labelMap x) := by
  intro i j e
  by_contra hij
  have h : (F.coordinate x.fiber.as i).val = (F.coordinate x.fiber.as j).val :=
    yonedaEquiv.symm.injective e
  exact (F.disjoint ι x.fiber.as hij _ (𝟙 _) (congrArg
    ((F.total.obj x.base).map (𝟙 (r.obj x.base)).op) h)).false hx.some

variable {x} {y : El (F.markings ι)}

theorem labelMap_natural (a : x ⟶ y) (i : ι) :
    F.labelMap x i ≫ F.total.map a.base = yoneda.map (r.map a.base) ≫ F.labelMap y i := by
  have h : x.fiber.as = (F.configurations ι).pull a.base y.fiber.as := Discrete.eq_of_hom a.fiber
  rw [labelMap, labelMap, yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_right,
    h]
  erw [F.coordinate_pull a.base y.fiber.as, F.pull_apply]

theorem labelMap_fixed (a : x ⟶ x) (ha : r.map a.base = 𝟙 _) (i : ι) :
    F.labelMap x i ≫ F.total.map a.base = F.labelMap x i := by
  rw [F.labelMap_natural a i, ha, yoneda.map_id, Category.id_comp]

end Nyll.ModuliOfCurves.Spaces.Family
