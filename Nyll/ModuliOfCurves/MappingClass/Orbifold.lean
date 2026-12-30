/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Topology.Algebra.MulAction

/-!
# The fundamental groupoid of a discrete quotient

For the action of a discrete group `G` on `T`, an arrow from `x` to `y`
is a group element `g` and a path from `g • x` to `y` up to homotopy
relative to its endpoints. We use the Grothendieck construction to
compose such arrows. If `T` is simply connected the projection to
`SingleObj G` is an equivalence, even in the presence of stabilizers.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Orbifold

open CategoryTheory

universe u v

variable (G : Type u) [Group G] (T : Type v) [TopologicalSpace T]
  [MulAction G T] [ContinuousConstSMul G T]

/-- The functor associated to a discrete group acting by continuous maps. -/
def action : SingleObj G ⥤ TopCat.{v} where
  obj _ := TopCat.of T
  map g := TopCat.ofHom ⟨fun x => (g : G) • x, continuous_const_smul _⟩
  map_id _ := by
    ext x
    exact one_smul G x
  map_comp g h := by
    ext x
    exact mul_smul (h : G) (g : G) x

/-- Apply the fundamental groupoid functor to the action. -/
abbrev diagram : SingleObj G ⥤ Cat.{v, v} :=
  action G T ⋙ FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat

/-- Path classes with a specified group element relating the endpoints. -/
abbrev Paths := Grothendieck (diagram G T)

/-- Object above a point of the parameter space. -/
abbrev point (x : T) : Paths G T := ⟨SingleObj.star G, ⟨x⟩⟩

/-- Explicit description of an arrow, retaining the chosen element of the group. -/
def arrow (x y : T) : (point G T x ⟶ point G T y) ≃
    Σ g : G, Path.Homotopic.Quotient (g • x) y where
  toFun f := ⟨f.base, f.fiber⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Projection to the one-object groupoid, finite stabilizers allowed. -/
abbrev projection : Paths G T ⥤ SingleObj G :=
  Grothendieck.forget (diagram G T)

theorem projection_comp {x y z : T} (p : point G T x ⟶ point G T y)
    (q : point G T y ⟶ point G T z) :
    (arrow G T x z (p ≫ q)).1 = (arrow G T y z q).1 * (arrow G T x y p).1 := rfl

variable [SimplyConnectedSpace T]

instance projectionFull : (projection G T).Full where
  map_surjective {a b} g := by
    refine ⟨⟨g, ?_⟩, rfl⟩
    exact (((simply_connected_iff_unique_homotopic T).mp inferInstance).2
      (@SMul.smul G T _ g a.fiber.as) b.fiber.as).some.default

private theorem samePath (x y : T) (p q : Path.Homotopic.Quotient x y) : p = q :=
  Subsingleton.elim _ _

instance projectionFaithful : (projection G T).Faithful where
  map_injective {a b f g} h := by
    apply Grothendieck.ext f g h
    exact samePath T (@SMul.smul G T _ g.base a.fiber.as) b.fiber.as _ _

instance projectionEquivalence : (projection G T).IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := ⟨fun _ => ⟨point G T (Classical.arbitrary T), ⟨Iso.refl _⟩⟩⟩

end Nyll.ModuliOfCurves.Orbifold
