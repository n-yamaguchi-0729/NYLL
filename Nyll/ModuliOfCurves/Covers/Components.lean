/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.BaseChange
public import Nyll.ModuliOfCurves.Covers.Equivalence

/-!
# Recovering the global maps of finite étale covers

A compatible collection of maps on tests determines a morphism of covers.
The evaluation functors jointly detect equalities and isomorphisms. We
also give a constructor for forming a cover from finite étale schemes
and their base-change identifications.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry BaseChange

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {X Y : Cover r}

/-- The underlying scheme morphism on a single test. -/
def underlying {U : Scheme.{u}} {A B : FiniteEtale U} (f : A ⟶ B) : A.left ⟶ B.left :=
  f.hom.left

theorem underlying_comp {U : Scheme.{u}} {A B C : FiniteEtale U} (f : A ⟶ B) (g : B ⟶ C) :
    underlying (f ≫ g) = underlying f ≫ underlying g := rfl

theorem underlying_over {U : Scheme.{u}} {A B : FiniteEtale U} (f : A ⟶ B) :
    underlying f ≫ B.hom = A.hom := MorphismProperty.Over.w f

/-- Form a morphism from morphisms on tests which commute with the transitions. -/
def ofComponents (k : ∀ d, (evaluation r d).obj X ⟶ (evaluation r d).obj Y)
    (h : ∀ ⦃d e⦄ (f : d ⟶ e), X.total.map f ≫ underlying (k e) =
      underlying (k d) ≫ Y.total.map f) : X ⟶ Y :=
  ⟨⟨fun d => underlying (k d), h⟩, fun d => underlying_over (k d)⟩

theorem evaluation_ext {f g : X ⟶ Y} (h : ∀ d, (evaluation r d).map f = (evaluation r d).map g) :
    f = g :=
  Hom.ext (NatTrans.ext (funext fun d => congrArg underlying (h d)))

theorem isIso_of_evaluation (f : X ⟶ Y) (h : ∀ d, IsIso ((evaluation r d).map f)) : IsIso f := by
  have h' (d : D) : IsIso (f.map.app d) := by
    let W := FiniteEtale.forget (r.obj d) ⋙ Over.forget (r.obj d)
    exact inferInstanceAs (IsIso (W.map ((evaluation r d).map f)))
  let : IsIso f.map := NatIso.isIso_of_isIso_app f.map
  let e := isoMk (X := X) (Y := Y) (asIso f.map) f.over
  exact inferInstanceAs (IsIso e.hom)

/-- Assemble finite étale schemes whose transition isomorphisms induce a functor. -/
def ofBaseChangeIsos (A : ∀ d, FiniteEtale (r.obj d))
    (t : ∀ ⦃d e⦄ (f : d ⟶ e), A d ≅ (FiniteEtale.pullback (r.map f)).obj (A e))
    (hi : ∀ d, top (r.map (𝟙 d)) (t (𝟙 d)).hom = 𝟙 (A d).left)
    (hc : ∀ ⦃d e k⦄ (f : d ⟶ e) (g : e ⟶ k), top (r.map (f ≫ g)) (t (f ≫ g)).hom =
      top (r.map f) (t f).hom ≫ top (r.map g) (t g).hom) : Cover r where
  total :=
    { obj := fun d => (A d).left
      map := fun {_ _} f => top (r.map f) (t f).hom
      map_id := hi
      map_comp := fun {_ _ _} f g => hc f g }
  proj :=
    { app := fun d => (A d).hom
      naturality := fun {_ _} f => top_over (r.map f) (t f).hom }
  cartesian f := top_isPullback (r.map f) (t f)
  finiteEtale d := (A d).prop

end Nyll.ModuliOfCurves.Cover
