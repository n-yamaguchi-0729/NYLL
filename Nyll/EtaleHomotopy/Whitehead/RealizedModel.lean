/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.SharpUnit
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Realization
public import Nyll.EtaleHomotopy.Relative.SingularKan
public import Nyll.EtaleHomotopy.Whitehead.ModelConnected
public import Nyll.EtaleHomotopy.Whitehead.SingularFunctor

/-!
# A natural Kan model for each pointed homotopy type

The unit of realization and singular complex supplies an isomorphism
after localization. Morphisms between the chosen models may consequently
be represented by actual pointed simplicial maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.Coskeleton

open PointedSSet

instance singularModel_kan (T : HoPointedSSet.{u}) :
    SSet.KanComplex (singularModel T).right :=
  GeometricHorn.singularKanComplex (SSet.toTop.obj (representative T).right)

/-- The unit identifies each homotopy type with the type of its singular model. -/
def comparisonIso : 𝟭 HoPointedSSet.{u} ≅ singularQuotient ⋙ toLocalization := by
  have : IsIso (Functor.whiskerRight singularUnit.{u} pointedHomotopyType) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun X ↦ isIso_pointedHomotopyType_map (f := singularUnit.app X)
      (simplicialWeakEquivalence_realizationUnit X.right)
  refine (Localization.fullyFaithfulWhiskeringLeft pointedHomotopyType
    pointedWeakEquivalences HoPointedSSet).preimageIso ?_
  exact asIso (Functor.whiskerRight singularUnit pointedHomotopyType) ≪≫
    (Functor.isoWhiskerRight singularQuotientIso toLocalization).symm

instance singularModel_preconnected (T : ConnectedHoPointedSSet.{u}) :
    (singularModel T.obj).right.IsPreconnected :=
  Whitehead.isPreconnected_model (T := T) (comparisonIso.app T.obj)

theorem exists_representative {S T : HoPointedSSet.{u}} (a : S ⟶ T) :
    ∃ f : singularModel S ⟶ singularModel T, quotient.map f = singularQuotient.map a :=
  quotient.map_surjective (singularQuotient.map a)

@[reassoc]
theorem model_naturality {S T : HoPointedSSet.{u}} {a : S ⟶ T}
    {f : singularModel S ⟶ singularModel T} (h : quotient.map f = singularQuotient.map a) :
    a ≫ (comparisonIso.app T).hom = (comparisonIso.app S).hom ≫ pointedHomotopyType.map f := by
  exact (comparisonIso.hom.naturality a).trans (congrArg
    (fun g ↦ (comparisonIso.app S).hom ≫ toLocalization.map g) h.symm)

end EtaleHomotopy.Coskeleton
