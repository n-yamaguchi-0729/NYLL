/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Gluing

/-!
# Functoriality of realization and evaluation

Maps of algebraic covers give natural transformations on paths and
changes of test. Evaluation on this system is precisely the algebraic
fiber functor.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω]

namespace Transport

open Diagram

variable (T : Transport r P Ω) {X Y : Cover r}

/-- Assemble a family of morphisms on the charts, compatible with glue. -/
def assemble (a : ∀ d, T.piece X d ⟶ T.piece Y d)
    (h : ∀ ⦃d e⦄ (f : d ⟶ e), a d ≫ T.glue Y f =
      T.glue X f ≫ Functor.whiskerLeft (P.map f).toFunctor (a e)) :
    T.system X ⟶ T.system Y :=
  ObjectProperty.homMk
    { app := fun x => (a x.base).app x.fiber
      naturality := by
        intro x y p
        change ((T.glue X p.base).app x.fiber ≫ (T.piece X y.base).map p.fiber) ≫
          (a y.base).app y.fiber =
          (a x.base).app x.fiber ≫ (T.glue Y p.base).app x.fiber ≫
            (T.piece Y y.base).map p.fiber
        have k : (a x.base).app x.fiber ≫ (T.glue Y p.base).app x.fiber =
            (T.glue X p.base).app x.fiber ≫
              (a y.base).app ((P.map p.base).toFunctor.obj x.fiber) :=
          NatTrans.congr_app (h p.base) x.fiber
        rw [Category.assoc, (a y.base).naturality p.fiber,
          ← Category.assoc ((a x.base).app x.fiber), k, Category.assoc] }

/-- Restrict a map between realized systems to a single test. -/
def onChart (φ : T.system X ⟶ T.system Y) (d : D) : T.piece X d ⟶ T.piece Y d where
  app x := φ.hom.app ⟨d, x⟩
  naturality := by
    intro x y p
    have h := φ.hom.naturality ((Grothendieck.ι P d).map p)
    rw [system_chart, system_chart] at h
    exact h

theorem onChart_compatible (φ : T.system X ⟶ T.system Y) {d e : D} (f : d ⟶ e) :
    T.onChart φ d ≫ T.glue Y f =
      T.glue X f ≫ Functor.whiskerLeft (P.map f).toFunctor (T.onChart φ e) := by
  apply NatTrans.ext
  funext x
  have h := φ.hom.naturality (step (P := P) f x)
  rw [system_step, system_step] at h
  exact h.symm

/-- The local system of all fibers of a cover with all their transports. -/
def coverFunctor : Cover r ⥤ Systems P where
  obj := T.system
  map {X Y} φ := T.assemble (X := X) (Y := Y)
    (fun d => (T.realize d).map ((Cover.evaluation r d).map φ)) (by
      intro d e f
      exact T.cross_natural f (A := (Cover.evaluation r d).obj X)
        (A' := (Cover.evaluation r d).obj Y) (B := (Cover.evaluation r e).obj X)
        (B' := (Cover.evaluation r e).obj Y) (X.proj.naturality f) (Y.proj.naturality f)
        ((Cover.evaluation r d).map φ) ((Cover.evaluation r e).map φ) (φ.map.naturality f).symm)
  map_id X := by
    apply (locallyConstant P).ι.map_injective
    apply NatTrans.ext
    funext x
    exact (Cover.evaluation r x.base ⋙ FiniteEtale.fiber (T.point x.base x.fiber)).map_id X
  map_comp φ ψ := by
    apply (locallyConstant P).ι.map_injective
    apply NatTrans.ext
    funext x
    exact (Cover.evaluation r x.base ⋙ FiniteEtale.fiber (T.point x.base x.fiber)).map_comp φ ψ

theorem evaluation_eq (d : D) (x : P.obj d) :
    T.coverFunctor ⋙ evaluate P ⟨d, x⟩ = Cover.fiber r d (T.point d x) := rfl

end Transport

end Nyll.ModuliOfCurves.Comparison
