/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Invariance
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Groupoid
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Reduction
public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Realization
public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Inverse

/-!
# Weak equivalences and local cohomology

Extend the coefficient system from a simplicial set to the singular
complex of its realization by the equivalence of fundamental groupoids.
The integral comparison on coverings then proves invariance for every
simplicial weak equivalence and every local system.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} (q : ℕ)

/-- All abelian local coefficients are detected by the integral comparison on coverings. -/
theorem isIso_pullCohomology_of_integral (f : X ⟶ Y)
    (h : CartesianCover.IntegralEquivalence f) (L : LocalSystem Y AddCommGrpCat.{u}) :
    IsIso (L.pullCohomology q f) := by
  have := quasiIso_pullCochains_of_cover f (fun _ _ _ hp hs ↦ h hp hs) L
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).mp (this.quasiIsoAt q)

/-- The realization unit preserves cohomology with any local coefficients on the target. -/
theorem isIso_pullCohomology_realizationUnit (X : SSet.{u})
    (L : LocalSystem (TopCat.toSSet.obj (SSet.toTop.obj X)) AddCommGrpCat.{u}) :
    IsIso (L.pullCohomology q (sSetTopAdj.unit.app X)) :=
  isIso_pullCohomology_of_integral q _ (CartesianCover.realizationComparison X) L

/-- The pullback property is invariant under a change of coefficient system by an isomorphism. -/
theorem isIso_pullCohomology_of_iso (f : X ⟶ Y) {L K : LocalSystem Y AddCommGrpCat.{u}}
    (e : L ≅ K) (h : IsIso (L.pullCohomology q f)) : IsIso (K.pullCohomology q f) := by
  let i := (cohomologyFunctor Y q).mapIso e
  have eq : K.pullCohomology q f = i.inv ≫ L.pullCohomology q f ≫
      (cohomologyFunctor X q).map ((pullbackFunctor _ f).map e.hom) :=
    (i.inv_hom_id_assoc _).symm.trans (congrArg (i.inv ≫ ·) (pullCohomology_naturality q e.hom f))
  rw [eq]
  exact IsIso.comp_isIso' i.isIso_inv (IsIso.comp_isIso' h
    ((cohomologyFunctor X q).mapIso ((pullbackFunctor _ f).mapIso e)).isIso_hom)

/-- Every weak equivalence of simplicial sets induces isomorphisms in local cohomology. -/
theorem isIso_pullCohomology_of_weakEquivalence (f : X ⟶ Y) (hf : simplicialWeakEquivalences f)
    (L : LocalSystem Y AddCommGrpCat.{u}) : IsIso (L.pullCohomology q f) := by
  let u := sSetTopAdj.unit
  let F := pullbackFunctor AddCommGrpCat.{u} (u.app Y)
  have := isEquivalence_realizationUnit Y
  have : F.IsEquivalence := isEquivalence_pullbackFunctor _ _
  let K := F.objPreimage L
  refine isIso_pullCohomology_of_iso q f (L := K.pullback (u.app Y)) (F.objObjPreimageIso L) ?_
  have ht : IsIso (K.pullCohomology q (f ≫ u.app Y)) := by
    have eq : f ≫ u.app Y = u.app X ≫ TopCat.toSSet.map (SSet.toTop.map f) := u.naturality f
    rw [eq, pullCohomology_comp]
    obtain ⟨e, he⟩ := hf
    exact IsIso.comp_isIso'
      (isIso_pullCohomology_of_integral q _
        (CartesianCover.IntegralEquivalence.singular_of_equiv _ e he) K)
      (isIso_pullCohomology_realizationUnit q X _)
  rw [pullCohomology_comp] at ht
  have hu := isIso_pullCohomology_realizationUnit q Y K
  have he := IsIso.inv_hom_id_assoc (K.pullCohomology q (u.app Y))
    ((K.pullback (u.app Y)).pullCohomology q f)
  rw [← he]
  exact IsIso.comp_isIso' (asIso (K.pullCohomology q (u.app Y))).isIso_inv ht

end EtaleHomotopy.LocalSystem
