/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.GeometricTransport
public import Mathlib.CategoryTheory.Grothendieck

/-!
# Path transport on a diagram of test schemes

A diagram of paths over the tests comes with points, transport in each
scheme, and its compatibility with squares of finite étale morphisms.
These data are local to the individual tests. There is no comparison
hypothesis on covers of the stack.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D]

/-- Realization of paths on the test schemes as paths between geometric
fiber functors, functorial in morphisms of tests. -/
structure Transport (r : D ⥤ Scheme.{u}) (P : D ⥤ Cat.{u, u}) (Ω : Type u) [Field Ω] where
  /-- A point of a test scheme for each object of its path category. -/
  point : ∀ d, P.obj d → (Spec (.of Ω) ⟶ r.obj d)
  /-- Points are natural under change of test. -/
  over : ∀ {d e} (f : d ⟶ e) (x : P.obj d),
    point d x ≫ r.map f = point e ((P.map f).toFunctor.obj x)
  /-- Parallel transport of fibers of all finite étale covers of a test. -/
  path : ∀ {d} {x y : P.obj d}, (x ⟶ y) →
    (FiniteEtale.fiber (point d x) ≅ FiniteEtale.fiber (point d y))
  /-- Constant paths act trivially. -/
  path_id : ∀ {d} (x : P.obj d), path (𝟙 x) = Iso.refl _
  /-- Transport respects concatenation. -/
  path_comp : ∀ {d} {x y z : P.obj d} (p : x ⟶ y) (q : y ⟶ z),
    path (p ≫ q) = path p ≪≫ path q
  /-- Changing tests commutes with parallel transport. -/
  natural : ∀ {d e} (f : d ⟶ e) {A : FiniteEtale (r.obj d)} {B : FiniteEtale (r.obj e)}
    (a : A.left ⟶ B.left) (h : a ≫ B.hom = A.hom ≫ r.map f)
    {x y : P.obj d} (p : x ⟶ y),
    (path p).hom.app A ≫ send (respects_of_square (A := A) (B := B) h (over f y)) =
      send (respects_of_square (A := A) (B := B) h (over f x)) ≫
        (path ((P.map f).toFunctor.map p)).hom.app B

variable {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}} {Ω : Type u} [Field Ω]

namespace Transport

variable (T : Transport r P Ω) (d : D)

/-- The finite local system of one finite étale scheme. -/
def realize : FiniteEtale (r.obj d) ⥤ P.obj d ⥤ FintypeCat.{u} where
  obj A :=
    { obj := fun x => (FiniteEtale.fiber (T.point d x)).obj A
      map := fun p => (T.path p).hom.app A
      map_id := fun x => by rw [T.path_id]; rfl
      map_comp := fun p q => by rw [T.path_comp]; rfl }
  map a :=
    { app := fun x => (FiniteEtale.fiber (T.point d x)).map a
      naturality := fun _ _ p => ((T.path p).hom.naturality a).symm }
  map_id A := by
    apply NatTrans.ext
    funext x
    exact (FiniteEtale.fiber (T.point d x)).map_id A
  map_comp a b := by
    apply NatTrans.ext
    funext x
    exact (FiniteEtale.fiber (T.point d x)).map_comp a b

instance realize_map_iso (A : FiniteEtale (r.obj d)) {x y : P.obj d} (p : x ⟶ y) :
    IsIso (((T.realize d).obj A).map p) :=
  inferInstanceAs (IsIso ((T.path p).hom.app A))

variable {d} {e : D} (f : d ⟶ e) {A : FiniteEtale (r.obj d)} {B : FiniteEtale (r.obj e)}
  (a : A.left ⟶ B.left) (h : a ≫ B.hom = A.hom ≫ r.map f)

/-- A square induces a morphism of local systems over the source test. -/
def cross : (T.realize d).obj A ⟶ (P.map f).toFunctor ⋙ (T.realize e).obj B where
  app x := send (respects_of_square (A := A) (B := B) h (T.over f x))
  naturality _ _ p := T.natural f (A := A) (B := B) a h p

theorem cross_iso (s : IsPullback a A.hom B.hom (r.map f)) :
    IsIso (T.cross f (A := A) (B := B) a h) := by
  have : ∀ x, IsIso ((T.cross f (A := A) (B := B) a h).app x) :=
    fun x => send_iso (respects_of_square (A := A) (B := B) h (T.over f x)) s (T.over f x)
  exact NatIso.isIso_of_isIso_app _

end Transport

end Nyll.ModuliOfCurves.Comparison
