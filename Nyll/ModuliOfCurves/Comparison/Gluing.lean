/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Squares
public import Nyll.ModuliOfCurves.Comparison.Assemble

/-!
# Realizing finite étale covers on the diagram of paths

The transition squares in an algebraic cover identify the restrictions
of the local systems. We retain the values at each geometric point and
the precise transport under every change of test.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω]

namespace Transport

open Cover Diagram

variable (T : Transport r P Ω) {d e i : D} {A A' : FiniteEtale (r.obj d)}
  {B B' : FiniteEtale (r.obj e)}

theorem cross_congr (f : d ⟶ e) {a a' : A.left ⟶ B.left}
    (h : a ≫ B.hom = A.hom ≫ r.map f) (k : a' ≫ B.hom = A.hom ≫ r.map f)
    (p : a = a') :
    T.cross f (A := A) (B := B) a h = T.cross f (A := A) (B := B) a' k := by
  subst a'
  rfl

theorem cross_natural (f : d ⟶ e) {a : A.left ⟶ B.left} {a' : A'.left ⟶ B'.left}
    (h : a ≫ B.hom = A.hom ≫ r.map f) (k : a' ≫ B'.hom = A'.hom ≫ r.map f)
    (j : A ⟶ A') (l : B ⟶ B') (p : j.hom.left ≫ a' = a ≫ l.hom.left) :
    (T.realize d).map j ≫ T.cross f (A := A') (B := B') a' k =
      T.cross f (A := A) (B := B) a h ≫
        Functor.whiskerLeft (P.map f).toFunctor ((T.realize e).map l) := by
  have hj : j.hom.left ≫ a' ≫ B'.hom = A.hom ≫ r.map f :=
    (congrArg (j.hom.left ≫ ·) k).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ r.map f) (MorphismProperty.Over.w j)))
  have hl : (a ≫ l.hom.left) ≫ B'.hom = A.hom ≫ r.map f :=
    (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (MorphismProperty.Over.w l)).trans h)
  exact (T.cross_pre f (A := A') (B := B') k j hj).trans
    ((T.cross_congr f (A := A) (B := B') _ hl p).trans
      (T.cross_post f (A := A) (B := B) h l hl).symm)

variable (X : Cover r)

/-- The local system attached to the finite étale scheme in one chart. -/
abbrev piece (d : D) := (T.realize d).obj ((Cover.evaluation r d).obj X)

/-- The actual transition of a cartesian family, evaluated on each fiber. -/
def glue (f : d ⟶ e) : T.piece X d ⟶ (P.map f).toFunctor ⋙ T.piece X e :=
  T.cross f (A := (Cover.evaluation r d).obj X) (B := (Cover.evaluation r e).obj X)
    (X.total.map f) (X.proj.naturality f)

instance glue_iso (f : d ⟶ e) : IsIso (T.glue X f) :=
  T.cross_iso f (A := (Cover.evaluation r d).obj X) (B := (Cover.evaluation r e).obj X)
    (X.total.map f) (X.proj.naturality f) (X.cartesian f)

theorem glue_id (d : D) : T.glue X (𝟙 d) = eqToHom (by rw [P.map_id]; rfl) :=
  T.cross_id (A := (Cover.evaluation r d).obj X) (X.proj.naturality _) (X.total.map_id _)

theorem glue_comp (d e i : D) (f : d ⟶ e) (g : e ⟶ i) :
    T.glue X (f ≫ g) = T.glue X f ≫
      Functor.whiskerLeft (P.map f).toFunctor (T.glue X g) ≫
      eqToHom (by rw [P.map_comp]; rfl) :=
  T.cross_comp f g (A := (Cover.evaluation r d).obj X) (B := (Cover.evaluation r e).obj X)
    (C := (Cover.evaluation r i).obj X) (X.proj.naturality _) (X.proj.naturality _)
    (X.proj.naturality _) (X.total.map_comp f g).symm

/-- Glue the local systems on the charts. -/
def system : Systems P where
  obj := Diagram.assemble (T.piece X) (T.glue X) (T.glue_id X) (T.glue_comp X)
  property {x y} p := by
    have h : IsIso ((T.glue X p.base).app x.fiber) := inferInstance
    have k : IsIso ((T.piece X y.base).map p.fiber) :=
      T.realize_map_iso _ _ _
    exact inferInstanceAs (IsIso ((T.glue X p.base).app x.fiber ≫
      (T.piece X y.base).map p.fiber))

theorem system_step (f : d ⟶ e) (x : P.obj d) :
    (T.system X).obj.map (step (P := P) f x) = (T.glue X f).app x :=
  Diagram.assemble_step (T.piece X) (T.glue X) (T.glue_id X) (T.glue_comp X) f x

theorem system_chart {x y : P.obj d} (p : x ⟶ y) :
    (T.system X).obj.map ((Grothendieck.ι P d).map p) = (T.piece X d).map p :=
  Diagram.assemble_chart (T.piece X) (T.glue X) (T.glue_id X) (T.glue_comp X) p

end Transport

end Nyll.ModuliOfCurves.Comparison
