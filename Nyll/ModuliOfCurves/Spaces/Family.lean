/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Cartesian

/-!
# Families of presheaves with varying base scheme

The total presheaves are over the original big site. The section over an
object of the indexing category is an element lying above the identity.
Every cartesian transition gives an equivalence with the fiber over the
base morphism, which determines the restriction of sections uniquely.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces

open CategoryTheory AlgebraicGeometry Opposite

universe u v w v' w'

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}

/-- A family of presheaves over the varying test schemes of r. -/
structure Family (r : D ⥤ BigFppfOver B S hS) where
  /-- Total presheaves on the big site. -/
  total : D ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  /-- Projection to the presheaf of the base scheme. -/
  proj : total ⟶ r ⋙ yoneda
  /-- All transition maps are base changes. -/
  cartesian : ∀ {d e : D} (g : d ⟶ e),
    IsPullback (total.map g) (proj.app d) (proj.app e) (yoneda.map (r.map g))

namespace Family

variable (F : Family r)

/-- Pull back an indexed family by precomposition. -/
def reindex {E : Type w'} [Category.{v'} E] (y : E ⥤ D) : Family (y ⋙ r) where
  total := y ⋙ F.total
  proj := Functor.whiskerLeft y F.proj
  cartesian g := F.cartesian (y.map g)

/-- A section over the base of a given object. -/
abbrev Section (d : D) :=
  {x : (F.total.obj d).obj (op (r.obj d)) //
    (F.proj.app d).app (op (r.obj d)) x = 𝟙 (r.obj d)}

variable {d e l : D}

/-- The same sections, viewed in the original family over the given base morphism. -/
def sectionEquiv (g : d ⟶ e) :
    F.Section d ≃ {x : (F.total.obj e).obj (op (r.obj d)) //
      (F.proj.app e).app (op (r.obj d)) x = r.map g} := by
  let T := op (r.obj d)
  have he : (yoneda.map (r.map g)).app T (𝟙 (r.obj d)) = r.map g :=
    Category.id_comp (r.map g)
  let φ : F.Section d → {x : (F.total.obj e).obj T // (F.proj.app e).app T x = r.map g} :=
    fun x => ⟨(F.total.map g).app T x.val, by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.cartesian g).w T) x.val
      exact h.trans ((congrArg ((yoneda.map (r.map g)).app T) x.property).trans he)⟩
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (point_ext (F.cartesian g) (congrArg Subtype.val h)
      (x.property.trans y.property.symm))
  · intro y
    obtain ⟨x, hx, hxy⟩ := point_lift (F.cartesian g) y.val (𝟙 (r.obj d))
      (y.property.trans he.symm)
    exact ⟨⟨x, hxy⟩, Subtype.ext hx⟩

/-- Restrict a point in its original total presheaf. -/
def restrictPoint (g : d ⟶ e) (s : F.Section e) :
    {x : (F.total.obj e).obj (op (r.obj d)) //
      (F.proj.app e).app (op (r.obj d)) x = r.map g} :=
  ⟨(F.total.obj e).map (r.map g).op s.val, by
    exact ((F.proj.app e).naturality_apply (r.map g).op s.val).trans
      ((congrArg ((yoneda.obj (r.obj e)).map (r.map g).op) s.property).trans
        (Category.comp_id (r.map g)))⟩

/-- Restriction of a section along a morphism of families. -/
def pull (g : d ⟶ e) (s : F.Section e) : F.Section d :=
  (F.sectionEquiv g).symm (F.restrictPoint g s)

theorem pull_apply (g : d ⟶ e) (s : F.Section e) :
    (F.total.map g).app (op (r.obj d)) (F.pull g s).val =
      (F.total.obj e).map (r.map g).op s.val :=
  congrArg Subtype.val ((F.sectionEquiv g).apply_symm_apply (F.restrictPoint g s))

theorem pull_id (d : D) (s : F.Section d) : F.pull (𝟙 d) s = s := by
  apply Subtype.ext
  have h := F.pull_apply (𝟙 d) s
  rw [F.total.map_id, r.map_id, op_id, (F.total.obj d).map_id] at h
  exact h

theorem pull_comp (g : d ⟶ e) (k : e ⟶ l) (s : F.Section l) :
    F.pull (g ≫ k) s = F.pull g (F.pull k s) := by
  apply (F.sectionEquiv (g ≫ k)).injective
  apply Subtype.ext
  change (F.total.map (g ≫ k)).app _ (F.pull (g ≫ k) s).val =
    (F.total.map (g ≫ k)).app _ (F.pull g (F.pull k s)).val
  rw [F.pull_apply, F.total.map_comp, NatTrans.comp_app_apply, F.pull_apply,
    (F.total.map k).naturality_apply, F.pull_apply, r.map_comp, op_comp,
    (F.total.obj l).map_comp_apply]

/-- The presheaf of sections on the indexing category. -/
def sections : Dᵒᵖ ⥤ Type u where
  obj d := F.Section d.unop
  map g := ↾F.pull g.unop
  map_id d := by
    apply ConcreteCategory.hom_ext
    exact F.pull_id d.unop
  map_comp g k := by
    apply ConcreteCategory.hom_ext
    exact F.pull_comp k.unop g.unop

end Family

end Nyll.ModuliOfCurves.Spaces
