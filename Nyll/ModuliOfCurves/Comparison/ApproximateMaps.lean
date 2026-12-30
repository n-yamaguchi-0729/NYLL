/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Equivalence
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Maps of covers are detected on connected categories of models

A map of two restricted covers extends uniquely as soon as each
test admits a model in the chosen subdiagram and the category of
such models is connected. Equalization of parallel arrows is not needed.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w v' w'

namespace Approximation

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {j : E ⥤ D}

variable {X Y : Cover r} (m : (Cover.restrict r j).obj X ⟶ (Cover.restrict r j).obj Y)
  {d e : D}

/-- The given map on a model, as a map of its total schemes. -/
def component (a : E) : X.total.obj (j.obj a) ⟶ Y.total.obj (j.obj a) :=
  m.map.app a

/-- Pull a map back using one choice of model. -/
def atModel (i : StructuredArrow d j) : X.total.obj d ⟶ Y.total.obj d :=
  (Y.cartesian i.hom).lift (X.total.map i.hom ≫ component m i.right) (X.proj.app d)
    (by
      have h : component m i.right ≫ Y.proj.app (j.obj i.right) = X.proj.app (j.obj i.right) :=
        m.over i.right
      rw [Category.assoc, h, (X.cartesian i.hom).w])

theorem atModel_proj (i : StructuredArrow d j) :
    atModel m i ≫ Y.proj.app d = X.proj.app d :=
  (Y.cartesian i.hom).lift_snd _ _ _

theorem atModel_map (i : StructuredArrow d j) :
    atModel m i ≫ Y.total.map i.hom = X.total.map i.hom ≫ component m i.right :=
  (Y.cartesian i.hom).lift_fst _ _ _

theorem atModel_change {i k : StructuredArrow d j} (a : i ⟶ k) :
    atModel m i = atModel m k := by
  apply (Y.cartesian k.hom).hom_ext
  · have h : X.total.map (j.map a.right) ≫ component m k.right =
        component m i.right ≫ Y.total.map (j.map a.right) := m.map.naturality a.right
    rw [atModel_map, ← StructuredArrow.w a, Y.total.map_comp, ← Category.assoc, atModel_map,
      X.total.map_comp, Category.assoc, Category.assoc, h]
  · rw [atModel_proj, atModel_proj]

variable [∀ d : D, IsConnected (StructuredArrow d j)]

/-- The component of a lifted morphism on a general test. -/
def descend (d : D) : X.total.obj d ⟶ Y.total.obj d :=
  atModel m (Classical.arbitrary (StructuredArrow d j))

theorem descend_proj (d : D) : descend m d ≫ Y.proj.app d = X.proj.app d :=
  atModel_proj m _

theorem descend_map (i : StructuredArrow d j) :
    descend m d ≫ Y.total.map i.hom = X.total.map i.hom ≫ component m i.right := by
  have h : descend m d = atModel m i := constant_of_preserves_morphisms
    (atModel m) (fun _ _ a => atModel_change m a) _ i
  exact (congrArg (· ≫ Y.total.map i.hom) h).trans (atModel_map m i)

theorem descend_natural (f : d ⟶ e) :
    X.total.map f ≫ descend m e = descend m d ≫ Y.total.map f := by
  let i := Classical.arbitrary (StructuredArrow e j)
  apply (Y.cartesian i.hom).hom_ext
  · have h : descend m d ≫ Y.total.map (f ≫ i.hom) =
        X.total.map (f ≫ i.hom) ≫ component m i.right :=
      descend_map m ((StructuredArrow.map f).obj i)
    rw [Category.assoc, descend_map, Category.assoc, ← Y.total.map_comp, h,
      X.total.map_comp, Category.assoc]
  · rw [Category.assoc, descend_proj, (X.cartesian f).w, Category.assoc,
      (Y.cartesian f).w, ← Category.assoc, descend_proj]

/-- Pullback to every model fully determines morphisms of covers. -/
def fullyFaithful (r : D ⥤ Scheme.{u}) (j : E ⥤ D)
    [∀ d : D, IsConnected (StructuredArrow d j)] :
    (Cover.restrict r j).FullyFaithful where
  preimage m := ⟨⟨descend m, fun _ _ f => descend_natural m f⟩, descend_proj m⟩
  map_preimage := by
    intro X Y m
    apply Cover.Hom.ext
    apply NatTrans.ext
    funext e
    have h : descend m (j.obj e) ≫ Y.total.map (𝟙 (j.obj e)) =
        X.total.map (𝟙 (j.obj e)) ≫ component m e :=
      descend_map m (StructuredArrow.mk (𝟙 (j.obj e)))
    rw [Y.total.map_id, X.total.map_id, Category.comp_id, Category.id_comp] at h
    exact h
  preimage_map := by
    intro X Y m
    apply Cover.Hom.ext
    apply NatTrans.ext
    funext d
    let i := Classical.arbitrary (StructuredArrow d j)
    apply (Y.cartesian i.hom).hom_ext
    · exact (descend_map ((Cover.restrict r j).map m) i).trans (m.map.naturality i.hom)
    · exact (descend_proj ((Cover.restrict r j).map m) d).trans (m.over d).symm

end Approximation

end Nyll.ModuliOfCurves.Comparison
