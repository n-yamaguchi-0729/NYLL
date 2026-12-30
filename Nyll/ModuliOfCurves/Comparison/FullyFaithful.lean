/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.CoverFunctor
public import Nyll.ModuliOfCurves.Comparison.LiftSquares

/-!
# Full faithfulness on the diagram of tests

If realization is fully faithful on each test, compatible maps of
finite local systems on the whole diagram give unique maps of the
original algebraic covers.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω]

namespace Transport

variable (T : Transport r P Ω) [∀ d, (T.realize d).Faithful]
  {d e : D} {A A' : FiniteEtale (r.obj d)} {B B' : FiniteEtale (r.obj e)}

theorem square_of_cross (f : d ⟶ e) {a : A.left ⟶ B.left} {a' : A'.left ⟶ B'.left}
    (h : a ≫ B.hom = A.hom ≫ r.map f) (k : a' ≫ B'.hom = A'.hom ≫ r.map f)
    (j : A ⟶ A') (l : B ⟶ B')
    (p : (T.realize d).map j ≫ T.cross f (A := A') (B := B') a' k =
      T.cross f (A := A) (B := B) a h ≫
        Functor.whiskerLeft (P.map f).toFunctor ((T.realize e).map l)) :
    j.hom.left ≫ a' = a ≫ l.hom.left := by
  have hj : j.hom.left ≫ a' ≫ B'.hom = A.hom ≫ r.map f :=
    (congrArg (j.hom.left ≫ ·) k).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ r.map f) (MorphismProperty.Over.w j)))
  have hl : (a ≫ l.hom.left) ≫ B'.hom = A.hom ≫ r.map f :=
    (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (MorphismProperty.Over.w l)).trans h)
  exact T.cross_injective f (A := A) (B := B') ((Category.assoc _ _ _).trans hj) hl
    (((T.cross_pre f (A := A') (B := B') k j hj).symm.trans p).trans
      (T.cross_post f (A := A) (B := B) h l hl))

instance coverFunctor_faithful : T.coverFunctor.Faithful where
  map_injective {X Y a b} h := by
    apply Cover.Hom.ext
    apply NatTrans.ext
    funext d
    have hd : (T.realize d).map ((Cover.evaluation r d).map a) =
        (T.realize d).map ((Cover.evaluation r d).map b) :=
      congrArg (fun φ : T.system X ⟶ T.system Y => T.onChart φ d) h
    exact congrArg (fun φ : (Cover.evaluation r d).obj X ⟶ (Cover.evaluation r d).obj Y =>
      φ.hom.left) ((T.realize d).map_injective hd)

variable [∀ d, (T.realize d).Full] {X Y : Cover r}

/-- Algebraize a map on each individual chart. -/
def liftMapAt (a : T.system X ⟶ T.system Y) (d : D) :
    (Cover.evaluation r d).obj X ⟶ (Cover.evaluation r d).obj Y :=
  (T.realize d).preimage (T.onChart a d)

omit [∀ d, (T.realize d).Faithful] in
theorem realize_liftMapAt (a : T.system X ⟶ T.system Y) (d : D) :
    (T.realize d).map (T.liftMapAt a d) = T.onChart a d :=
  (T.realize d).map_preimage _

/-- Naturality on changes of test forces the algebraized arrows to glue. -/
def liftMap (a : T.system X ⟶ T.system Y) : X ⟶ Y where
  map :=
    { app := fun d => (T.liftMapAt a d).hom.left
      naturality := by
        intro d e f
        symm
        refine T.square_of_cross f (A := (Cover.evaluation r d).obj X)
          (A' := (Cover.evaluation r d).obj Y) (B := (Cover.evaluation r e).obj X)
          (B' := (Cover.evaluation r e).obj Y) (X.proj.naturality f) (Y.proj.naturality f)
          (T.liftMapAt a d) (T.liftMapAt a e) ?_
        rw [realize_liftMapAt, realize_liftMapAt]
        exact T.onChart_compatible a f }
  over d := MorphismProperty.Over.w (T.liftMapAt a d)

instance coverFunctor_full : T.coverFunctor.Full where
  map_surjective {X Y} a := by
    refine ⟨T.liftMap a, ?_⟩
    apply (locallyConstant P).ι.map_injective
    apply NatTrans.ext
    funext x
    exact NatTrans.congr_app (T.realize_liftMapAt a x.base) x.fiber

end Transport

end Nyll.ModuliOfCurves.Comparison
