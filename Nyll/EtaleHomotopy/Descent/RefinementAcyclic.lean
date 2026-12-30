/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementResolution
public import Nyll.EtaleHomotopy.Hypercover.Cofiltered

/-!
# Acyclicity of injective coefficients for hypercover sections

The resolution of Proposition 3.6 works for every coefficient group.
Test it on the group of cocycles of an injective sheaf. Injectivity
then lifts the entire group of cocycles to cochains in the preceding
degree. This gives positive-degree effaceability before and after the
filtered colimit of Theorem 3.8.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}}

namespace Hypercover

variable (U : Hypercover X) (I : LevelSheaf X) [Injective I] (n : ℕ)

/-- For injective coefficients, every morphism into the group of
positive-degree cocycles lifts to the preceding degree. -/
theorem sectionCochains_lift {R : Ab.{u + 1}}
    (z : R ⟶ ((sectionCochains I.obj).obj (op U)).X (n + 1))
    (hz : z ≫ ((sectionCochains I.obj).obj (op U)).d (n + 1) (n + 2) = 0) :
    ∃ y : R ⟶ ((sectionCochains I.obj).obj (op U)).X n,
      y ≫ ((sectionCochains I.obj).obj (op U)).d n (n + 1) = z := by
  let E := U.sheafResolutionHomEquiv R (n + 1) I
  let f := E.symm z
  have ef : U.sheafResolutionHomEquiv R (n + 1) I f = z := E.apply_symm_apply _
  have hf : (U.sheafResolution R).d (n + 2) ≫ f = 0 := by
    apply (U.sheafResolutionHomEquiv R (n + 2) I).injective
    erw [U.sheafResolutionHomEquiv_d, ef, hz, U.sheafResolutionHomEquiv_zero]
    rfl
  let h := (U.sheafResolution R).exact (n + 1)
  let g := h.descToInjective f hf
  refine ⟨U.sheafResolutionHomEquiv R n I g, ?_⟩
  have hg : (U.sheafResolution R).d (n + 1) ≫ g = f := h.comp_descToInjective f hf
  exact (U.sheafResolutionHomEquiv_d R n I g).symm.trans
    ((congrArg E hg).trans ef)

/-- Sections of an injective sheaf on any hypercover have no positive cohomology. -/
theorem sectionCochains_exactAt_succ : ((sectionCochains I.obj).obj (op U)).ExactAt (n + 1) := by
  let S := ((sectionCochains I.obj).obj (op U)).sc' n (n + 1) (n + 2)
  apply (((sectionCochains I.obj).obj (op U)).exactAt_iff' n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ _)).mpr
  apply S.exact_iff_epi_toCycles.mpr
  obtain ⟨y, hy⟩ := U.sectionCochains_lift I n S.iCycles S.iCycles_g
  have : IsSplitEpi S.toCycles := by
    refine IsSplitEpi.mk' ⟨y, ?_⟩
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, Category.id_comp]
    exact hy
  infer_instance

end Hypercover

/-- Hypercover cohomology of an abelian étale sheaf, formed over all
homotopy classes of refinements of ordinary hypercovers. -/
def hypercoverCohomology (X : Scheme.{u}) (n : ℕ) : LevelSheaf X ⥤ Ab.{u + 1} :=
  sheafToPresheaf X.smallEtaleTopology Ab.{u + 1} ⋙
    HR.sectionCohomologyFunctor X Ab.{u + 1} n ⋙ colim

namespace HR

variable (F : LevelSheaf X) (n : ℕ)

/-- The canonical morphism from one hypercover into the filtered colimit. -/
def cohomologyι (U : HR X) :
    (sectionCohomology F.obj n).obj (op U) ⟶ (hypercoverCohomology X n).obj F :=
  colimit.ι (sectionCohomology F.obj n) (op U)

@[reassoc]
theorem cohomologyι_refinement {U V : HR X} (φ : U ⟶ V) :
    (sectionCohomology F.obj n).map φ.op ≫ cohomologyι F n U = cohomologyι F n V :=
  colimit.w (sectionCohomology F.obj n) φ.op

@[reassoc]
theorem cohomologyι_naturality {F G : LevelSheaf X} (f : F ⟶ G) (U : HR X) :
    cohomologyι F n U ≫ (hypercoverCohomology X n).map f =
      (sectionCohomologyMap n f.hom).app (op U) ≫ cohomologyι G n U :=
  ι_colimMap (sectionCohomologyMap n f.hom) (op U)

/-- The entire positive-degree diagram of an injective sheaf vanishes. -/
theorem sectionCohomology_isZero (I : LevelSheaf X) [Injective I] :
    IsZero (sectionCohomology I.obj (n + 1)) :=
  (Functor.isZero_iff _).mpr fun U ↦ (U.unop.as.sectionCochains_exactAt_succ I n).isZero_homology

end HR

/-- Positive hypercover cohomology vanishes on injectives. -/
theorem hypercoverCohomology_isZero (I : LevelSheaf X) [Injective I] (n : ℕ) :
    IsZero ((hypercoverCohomology X (n + 1)).obj I) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext (F := HR.sectionCohomology I.obj (n + 1))
  intro U
  exact ((Functor.isZero_iff _).mp (HR.sectionCohomology_isZero n I) U).eq_of_src _ _

/-- One monomorphism of coefficients effaces all positive degrees simultaneously. -/
theorem hypercoverCohomology_effaceable (F : LevelSheaf X) :
    ∃ (G : LevelSheaf X) (f : F ⟶ G), Mono f ∧
      ∀ n : ℕ, (hypercoverCohomology X (n + 1)).map f = 0 :=
  ⟨Injective.under F, Injective.ι F, inferInstance,
    fun n ↦ (hypercoverCohomology_isZero (Injective.under F) n).eq_of_tgt _ _⟩

end EtaleHomotopy
