/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Fiber

/-!
# Inertia at an object of the test category

An automorphism of a marked curve over its base acts on every cartesian
cover and hence on the finite fiber. We construct the homomorphism, its
compatibility with restriction and its commutation with the action of the
test scheme. No injectivity of inertia in a fundamental group is assumed.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w v' w'

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u}) (d : D)

/-- Automorphisms of the object fixing the test scheme. -/
abbrev vertical := (r.mapAut d).ker

theorem vertical_map (a : vertical r d) : r.map a.val.asIso.hom = 𝟙 (r.obj d) :=
  congrArg (fun b : Aut (r.obj d) => b.asIso.hom) (show r.mapAut d a.val = 1 from a.property)

/-- A vertical automorphism acts on the cover over the test. -/
def onCover (a : vertical r d) (X : Cover r) :
    (evaluation r d).obj X ≅ (evaluation r d).obj X :=
  MorphismProperty.Over.isoMk (X.total.mapIso a.val.asIso) (by
    change X.total.map a.val.asIso.hom ≫ X.proj.app d = X.proj.app d
    rw [(X.cartesian _).w, vertical_map, Category.comp_id])

/-- These actions form an automorphism of the evaluation functor. -/
def onEvaluation : vertical r d →* Aut (evaluation r d) where
  toFun a := Aut.of (NatIso.ofComponents (onCover r d a) (by
    intro X Y k
    apply (FiniteEtale.forget (r.obj d)).map_injective
    exact Over.OverMorphism.ext (k.map.naturality a.val.asIso.hom).symm))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply (FiniteEtale.forget (r.obj d)).map_injective
    exact Over.OverMorphism.ext (X.total.map_id d)
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply (FiniteEtale.forget (r.obj d)).map_injective
    exact Over.OverMorphism.ext (X.total.map_comp b.val.asIso.hom a.val.asIso.hom)

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ r.obj d)

/-- The inertia homomorphism into the automorphisms of the fiber functor. -/
def inertia : vertical r d →* Aut (fiber r d ξ) :=
  (((Functor.whiskeringRight (Cover r) (FiniteEtale (r.obj d)) FintypeCat).obj
    (FiniteEtale.fiber ξ)).mapAut (evaluation r d)).comp (onEvaluation r d)

theorem pointHom_app (σ : Aut (FiniteEtale.fiber ξ)) (X : Cover r) :
    (pointHom r d ξ σ).asIso.hom.app X = σ.asIso.hom.app ((evaluation r d).obj X) := by
  change 𝟙 _ ≫ σ.asIso.hom.app ((evaluation r d).obj X) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Inertia defined over the test scheme commutes with its point homomorphism. -/
theorem inertia_commutes (a : vertical r d) (σ : Aut (FiniteEtale.fiber ξ)) :
    Commute (inertia r d ξ a) (pointHom r d ξ σ) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (pointHom r d ξ σ).asIso.hom.app X ≫ (inertia r d ξ a).asIso.hom.app X =
    (inertia r d ξ a).asIso.hom.app X ≫ (pointHom r d ξ σ).asIso.hom.app X
  rw [pointHom_app]
  exact (σ.asIso.hom.naturality (onCover r d a X).hom).symm

variable {E : Type w'} [Category.{v'} E] (y : E ⥤ D) (e : E)

/-- Apply the functor to a vertical automorphism. -/
def mapVertical : vertical (y ⋙ r) e →* vertical r (y.obj e) :=
  ((y.mapAut e).comp (vertical (y ⋙ r) e).subtype).codRestrict _ fun a => a.property

/-- Restriction of covers carries inertia to the inertia of the image object. -/
theorem map_inertia (z : Spec (.of Ω) ⟶ r.obj (y.obj e)) (a : vertical (y ⋙ r) e) :
    map r y e z (inertia (y ⋙ r) e z a) = inertia r (y.obj e) z (mapVertical r y e a) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact map_app r y e z _ X

end Nyll.ModuliOfCurves.Cover
