/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationZero
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# From integral homology to cohomology

The integral chains form a nonnegative complex of free abelian groups.
Thus a quasi-isomorphism between them is a homotopy equivalence.
Applying the contravariant additive Hom functor proves the corresponding
cohomology statement with arbitrary abelian coefficients.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : SSet.{u}}

private theorem projective_integralChains (X : SSet.{u}) (n : ℕ) :
    Projective ((X.chainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).X n) := by
  have : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) :=
    (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj _).mpr
      (Functor.PreservesEpimorphisms.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)
  exact inferInstanceAs (Projective (∐ fun _ : X _⦋n⦌ ↦ AddCommGrpCat.of (ULift.{u} ℤ)))

/-- A quasi-isomorphism on integral chains remains a quasi-isomorphism
after forming the cochains with values in any abelian group. -/
theorem quasiIso_chainComplexMap_of_integral (M : AddCommGrpCat.{u}) (f : X ⟶ Y)
    (h : QuasiIso (SSet.chainComplexMap f (AddCommGrpCat.of (ULift.{u} ℤ)))) :
    QuasiIso (SSet.chainComplexMap f (op M)) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let F := (preadditiveYoneda.obj M).rightOp
  have : PreservesColimits F := preservesColimits_rightOp _
  let i : (preadditiveYoneda.obj M).obj (op R) ≅ M :=
    AddEquiv.toAddCommGrpIso (AddCommGrpCat.uliftZMultiplesAddEquiv M)
  let e := SSet.chainComplexFunctorObjCompMapIso F R ≪≫
    (SSet.chainComplexFunctor _).mapIso i.symm.op
  have : ∀ n, Projective ((X.chainComplex R).X n) := projective_integralChains X
  have : ∀ n, Projective ((Y.chainComplex R).X n) := projective_integralChains Y
  have hf := (ChainComplex.quasiIso_iff_of_projective (SSet.chainComplexMap f R)).mp h
  have hg := F.homotopyEquivalences_mapHomologicalComplex_map _ hf
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso e (Arrow.mk f))).mp
    (homotopyEquivalences_le_quasiIso _ _ _ hg)

/-- An integral homology equivalence induces isomorphisms in simplicial
cohomology with arbitrary abelian coefficients, in all degrees. -/
theorem isIso_simplicialCohomology_map_of_integral (M : AddCommGrpCat.{u}) (n : ℕ) (f : X ⟶ Y)
    (h : QuasiIso (SSet.chainComplexMap f (AddCommGrpCat.of (ULift.{u} ℤ)))) :
    IsIso ((simplicialCohomology M n).map f.op) := by
  rw [isIso_simplicialCohomology_map_iff]
  have := quasiIso_chainComplexMap_of_integral M f h
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (QuasiIso.quasiIsoAt n)

end EtaleHomotopy
