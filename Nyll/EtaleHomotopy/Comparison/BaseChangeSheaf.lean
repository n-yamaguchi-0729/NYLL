/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangePresheaf
public import Nyll.EtaleHomotopy.Comparison.BaseChangeDelta
public import Nyll.EtaleHomotopy.Descent.RefinementRigidComparison
public import Nyll.EtaleHomotopy.Descent.EtaleDelta

/-!
# Pullback and the connecting maps of rigid hypercover cohomology

The inverse image unit gives a change of coefficients from sheaves
on the target to inverse image sheaves on the source. Its action on
the rigid colimit commutes with connecting homomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.HRR

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)

/-- The section pullback on the rigid colimit, in every degree. -/
def pullCohomology (n : ℕ) :
    hypercoverCohomology X n ⟶ inverseImage f.hom ⋙ hypercoverCohomology Y n where
  app F := pullPresheafCohomology f ((siteAdjunction f.hom _).unit.app F).hom n
  naturality F G g := pullPresheafCohomology_comm f n g.hom
    ((inverseImage f.hom).map g).hom ((siteAdjunction f.hom _).unit.app F).hom
    ((siteAdjunction f.hom _).unit.app G).hom
    ((sheafToPresheaf (etaleTopology X.obj) Ab.{u + 1}).congr_map
      ((siteAdjunction f.hom _).unit.naturality g))

/-- Pullback of a class is represented at the rigid inverse image stage. -/
@[reassoc]
theorem ι_pullCohomology (F : AbelianSheaf X.obj) (n : ℕ) (U : HRR P X.obj) :
    SimplicialHR.cohomologyι (toSimplicialHR X) F n U ≫ (pullCohomology f n).app F =
      HomologicalComplex.homologyMap ((ordinaryPullMap f U).pullSectionCochains
        ((siteAdjunction f.hom _).unit.app F).hom) n ≫
          SimplicialHR.cohomologyι (toSimplicialHR Y) ((inverseImage f.hom).obj F) n
            (pull f.hom U) :=
  ι_pullPresheafCohomology f ((siteAdjunction f.hom _).unit.app F).hom n U

variable {S : ShortComplex (AbelianSheaf X.obj)}

/-- Apply the inverse image unit to a short complex. -/
def pullSheafShortComplex (S : ShortComplex (AbelianSheaf X.obj)) :
    S.map (sheafToPresheaf _ Ab.{u + 1}) ⟶
      ((S.map (inverseImage f.hom)).map (sheafToPresheaf _ Ab.{u + 1})).map
        ((Functor.whiskeringLeft _ _ _).obj (siteMap f.hom).op) where
  τ₁ := ((siteAdjunction f.hom _).unit.app S.X₁).hom
  τ₂ := ((siteAdjunction f.hom _).unit.app S.X₂).hom
  τ₃ := ((siteAdjunction f.hom _).unit.app S.X₃).hom
  comm₁₂ := (sheafToPresheaf (etaleTopology X.obj) Ab.{u + 1}).congr_map
    ((siteAdjunction f.hom _).unit.naturality S.f).symm
  comm₂₃ := (sheafToPresheaf (etaleTopology X.obj) Ab.{u + 1}).congr_map
    ((siteAdjunction f.hom _).unit.naturality S.g).symm

/-- Connecting homomorphisms are natural under pullback of the rigid stages. -/
@[reassoc]
theorem pullCohomology_δ (hS : S.ShortExact) (n : ℕ) :
    (pullCohomology f n).app S.X₃ ≫
        (hypercoverDelta Y).δ (hS.map_of_exact (inverseImage f.hom)) n =
      (hypercoverDelta X).δ hS n ≫ (pullCohomology f (n + 1)).app S.X₁ :=
  (hypercoverPresheafDelta_vanishes X).transferδ (pullSheafShortComplex f S)
    (hypercoverPresheafDelta_vanishes Y) hS (hS.map_of_exact (inverseImage f.hom)) n
    (fun {_ _} η ↦ pullPresheafCohomology f η n) ((pullCohomology f (n + 1)).app S.X₁)
    (fun {_ _ _ _} l r a b h ↦ pullPresheafCohomology_comm f n l r a b h)
    (pullPresheafCohomology_δ f (RefinementDescent.pullCokernelSequence
      (pullSheafShortComplex f S)) (RefinementDescent.shortExact_cokernel
        (sheafToPresheaf (etaleTopology X.obj) Ab.{u + 1}) hS)
        (RefinementDescent.shortExact_cokernel (sheafToPresheaf (etaleTopology Y.obj) Ab.{u + 1})
          (hS.map_of_exact (inverseImage f.hom))) n)

end EtaleHomotopy.HRR
