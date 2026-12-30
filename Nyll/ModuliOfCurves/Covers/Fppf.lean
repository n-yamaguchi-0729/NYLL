/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Basic
public import StacksFrontier.AlgebraicGeometry.Stacks.FiniteEtaleCoversDescent
public import StacksFrontier.CategoryTheory.Sites.Stack.FibredOneMorphismPullback

/-!
# The classifier of a cartesian cover in the fppf stack of finite étale schemes

A finite étale scheme over a test stays inside the size bound of the
chosen site. Packaging the objects and transition squares gives a fibred
one-morphism to FÉt of Tag 0BLY. Under this morphism a descent datum of
test objects gives effective finite étale descent data by Tag 0BLZ.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}
  (X : Cover (r ⋙ BigFppfOver.toScheme B S hS))

theorem contains (d : D) : B.Contains (X.total.obj d) :=
  contains_of_isFinite_inf_etale B (X.proj.app d) (r.obj d).left.property (X.finiteEtale d).stacks

/-- The structure map, between objects of the chosen big site. -/
abbrev siteHom (d : D) : B.obj (X.contains d) ⟶ (r.obj d).left :=
  ⟨X.proj.app d⟩

/-- The total scheme is canonically an object of the slice over S. -/
abbrev siteTotal (d : D) : BigFppfOver B S hS :=
  Over.mk (X.siteHom d ≫ (r.obj d).hom)

/-- The projection within the slice. -/
abbrev siteProjection (d : D) : X.siteTotal d ⟶ r.obj d :=
  Over.homMk (X.siteHom d) rfl

variable {d e : D}

theorem siteMap_over (f : d ⟶ e) :
    (show B.obj (X.contains d) ⟶ B.obj (X.contains e) from ⟨X.total.map f⟩) ≫ X.siteHom e =
      X.siteHom d ≫ (r.map f).left :=
  ObjectProperty.hom_ext _ (X.cartesian f).w

/-- The transition between the total objects of two tests. -/
def siteMap (f : d ⟶ e) : X.siteTotal d ⟶ X.siteTotal e :=
  Over.homMk (show B.obj (X.contains d) ⟶ B.obj (X.contains e) from ⟨X.total.map f⟩) (by
    change _ ≫ X.siteHom e ≫ (r.obj e).hom = X.siteHom d ≫ (r.obj d).hom
    rw [← Category.assoc, siteMap_over, Category.assoc, Over.w])

theorem siteCartesian (f : d ⟶ e) :
    IsPullback (X.siteMap f) (X.siteProjection d) (X.siteProjection e) (r.map f) := by
  let H := BigFppfOver.toScheme B S hS
  let : ReflectsLimit (cospan (X.siteProjection e) (r.map f)) H :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  exact IsPullback.of_map_of_faithful H (X.cartesian f)

/-- Classify every test in the same fppf stack of finite étale covers. -/
def classifier : D ⥤ FiniteEtaleCovers B S hS where
  obj d := MorphismProperty.Arrow.mk (X.siteProjection d) (X.finiteEtale d).stacks
  map f := MorphismProperty.Arrow.homMk (X.siteMap f) (r.map f) (X.siteCartesian f).w
  map_id d := MorphismProperty.Arrow.Hom.ext
    (Over.OverMorphism.ext (ObjectProperty.hom_ext _ (X.total.map_id d))) (r.map_id d)
  map_comp f g := MorphismProperty.Arrow.Hom.ext
    (Over.OverMorphism.ext (ObjectProperty.hom_ext _ (X.total.map_comp f g))) (r.map_comp f g)

theorem classifier_fibred :
    Functor.IsFibredOneMorphism r (finiteEtaleProjection B S hS) X.classifier where
  comp_eq := rfl
  map_isStronglyCartesian := by
    intro T T' f d e φ hφ
    have h := finiteEtaleProjection_isStronglyCartesian_of_isPullback B S hS
      (X.classifier.map φ) rfl (X.siteCartesian φ)
    obtain ⟨⟩ := hφ.toIsHomLift
    exact h

/-- Effectivity of the classified finite étale schemes over a covering sieve.
This assertion does not require a global object inducing the test datum. -/
theorem effective [r.IsFibered] {U : BigFppfOver B S hS} (R : Sieve U)
    (hR : R ∈ BigFppfOver.topology B S hS U) (A : Functor.SieveDescentDatum r R) :
    (A.mapF X.classifier_fibred).IsEffective :=
  (finiteEtaleProjection_isStack B S hS).hasEffectiveDescent R hR _

end Nyll.ModuliOfCurves.Cover
