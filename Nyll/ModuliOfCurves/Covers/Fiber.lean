/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Terminal
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality

/-!
# The fiber functor on cartesian covers

The group of automorphisms of a finite-set-valued functor carries its
profinite topology before any Galois-category assertion. In particular
restriction gives continuous maps for arbitrary test categories. For a
terminal test the group is canonically the NYLL group of the base scheme.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.PreGaloisCategory

universe u v w v' w' v'' w''

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u})
  {Ω : Type u} [Field Ω] (d : D) (ξ : Spec (.of Ω) ⟶ r.obj d)

/-- Evaluate the cover over a test and take the ordinary finite étale fiber. -/
def fiber : Cover r ⥤ FintypeCat.{u} := evaluation r d ⋙ FiniteEtale.fiber ξ

/-- The map from the group of the test scheme into the group of the fiber functor. -/
def pointHom : Aut (FiniteEtale.fiber ξ) →ₜ* Aut (fiber r d ξ) :=
  autHomOfCompIso (evaluation r d) (Iso.refl _)

/-- Evaluation at a terminal object induces a topological group isomorphism. -/
def terminalEquiv (h : IsTerminal d) : Aut (FiniteEtale.fiber ξ) ≃ₜ* Aut (fiber r d ξ) := by
  let : (evaluation r d).IsEquivalence := (evaluationEquivalence r h).isEquivalence_functor
  exact autEquivOfCompIsoOfEquivalence (evaluation r d) (Iso.refl _)

theorem terminalEquiv_apply (h : IsTerminal d) (σ : Aut (FiniteEtale.fiber ξ)) :
    terminalEquiv r d ξ h σ = pointHom r d ξ σ := rfl

variable {E : Type w'} [Category.{v'} E] (y : E ⥤ D) (e : E)
  (z : Spec (.of Ω) ⟶ r.obj (y.obj e))

/-- The continuous homomorphism induced by the restriction of cartesian covers. -/
def map : Aut (fiber (y ⋙ r) e z) →ₜ* Aut (fiber r (y.obj e) z) :=
  autHomOfCompIso (restrict r y) (Iso.refl _)

theorem map_app (σ : Aut (fiber (y ⋙ r) e z)) (X : Cover r) :
    (map r y e z σ).asIso.hom.app X = σ.asIso.hom.app ((restrict r y).obj X) := by
  change 𝟙 _ ≫ σ.asIso.hom.app ((restrict r y).obj X) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

theorem map_id (σ : Aut (fiber r d ξ)) : map r (𝟭 D) d ξ σ = σ := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact map_app r (𝟭 D) d ξ σ X

theorem map_comp {A : Type w''} [Category.{v''} A] (x : A ⥤ E) (a : A)
    (w : Spec (.of Ω) ⟶ r.obj (y.obj (x.obj a))) (σ : Aut (fiber (x ⋙ y ⋙ r) a w)) :
    map r (x ⋙ y) a w σ = map r y (x.obj a) w (map (y ⋙ r) x a w σ) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact (map_app r (x ⋙ y) a w σ X).trans ((map_app r y (x.obj a) w _ X).trans
    (map_app (y ⋙ r) x a w σ ((restrict r y).obj X))).symm

theorem map_pointHom (σ : Aut (FiniteEtale.fiber z)) :
    map r y e z (pointHom (y ⋙ r) e z σ) = pointHom r (y.obj e) z σ := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact map_app r y e z (pointHom (y ⋙ r) e z σ) X

end Nyll.ModuliOfCurves.Cover
