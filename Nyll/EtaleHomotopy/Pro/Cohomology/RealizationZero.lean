/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Homotopy
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero

/-!
# Realization and degree-zero cohomology

Naturality of the coproduct description of zeroth homology, applied in
the opposite category, reduces the comparison to the bijection on
connected components. This argument works for general coefficients.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy

variable {X Y : SSet.{u}}

/-- On degree-zero homology the induced map sends the summand for a
component to the summand for its image. -/
theorem homology₀Iso_naturality {C : Type s} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] (R : C) (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ (Y.homology₀Iso R).hom =
      (X.homology₀Iso R).hom ≫ (sigmaConst.obj R).map (SSet.π₀Functor.map f) := by
  erw [← cancel_epi (X.homology₀Iso R).inv]
  refine Sigma.hom_ext _ _ fun c ↦ ?_
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [← SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom X R x]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [SSet.homologyMap, homologyπ_naturality_assoc,
    liftCycles_comp_cyclesMap_assoc, SSet.ι_chainComplexMap_f,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc]
  simp only [SSet.π₀Functor, sigmaConst_obj_obj, sigmaConst_obj_map, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, Iso.inv_hom_id_assoc, Sigma.ι_comp_map', SSet.mapπ₀_mk, Category.id_comp]

variable {A : Type s} [Category.{v} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] (M : A)

/-- Inverting a pullback on cohomology is equivalent to inverting the
corresponding map on homology in the opposite coefficient category. -/
theorem isIso_simplicialCohomology_map_iff (n : ℕ) (f : X ⟶ Y) :
    IsIso ((simplicialCohomology M n).map f.op) ↔ IsIso (SSet.homologyMap f (op M) n) :=
  (quasiIsoAt_iff_isIso_homologyMap
    ((unopFunctor _ _).map (SSet.chainComplexMap f (op M)).op) n).symm.trans
    ((quasiIsoAt_unopFunctor_map_iff _ _).trans (quasiIsoAt_iff_isIso_homologyMap _ _))

/-- A bijection on components induces an isomorphism on zeroth cohomology. -/
theorem isIso_simplicialCohomology_map_zero (f : X ⟶ Y) [IsIso (SSet.π₀Functor.map f)] :
    IsIso ((simplicialCohomology M 0).map f.op) := by
  rw [isIso_simplicialCohomology_map_iff]
  have : IsIso (SSet.homologyMap f (op M) 0 ≫ (Y.homology₀Iso (op M)).hom) := by
    rw [homology₀Iso_naturality]
    let e := asIso (SSet.π₀Functor.map f)
    exact ((X.homology₀Iso (op M)) ≪≫ (sigmaConst.obj (op M)).mapIso e).isIso_hom
  exact IsIso.of_isIso_comp_right _ (Y.homology₀Iso (op M)).hom

/-- The canonical comparison with singular cohomology of the realization
is an isomorphism in degree zero. -/
instance isIso_realizationCohomologyComparison_zero :
    IsIso (realizationCohomologyComparison.{u} M 0) := by
  have (X : SSet.{u}ᵒᵖ) : IsIso ((realizationCohomologyComparison M 0).app X) :=
    isIso_simplicialCohomology_map_zero M (sSetTopAdj.unit.app X.unop)
  exact NatIso.isIso_of_isIso_app _

namespace ProSSet

/-- The degree-zero comparison on pro-simplicial sets is an isomorphism
after taking the filtered colimit over the stages. -/
instance isIso_continuousCohomologyComparison_zero (M : AddCommGrpCat.{u}) :
    IsIso (continuousCohomologyComparison.{w, t} M 0) :=
  inferInstanceAs (IsIso ((Pro.extendFunctor.{w, t} _ _).map
    (Functor.whiskerRight (realizationCohomologyComparison M 0)
      AddCommGrpCat.uliftFunctor.{max w t})))

end ProSSet

end EtaleHomotopy
