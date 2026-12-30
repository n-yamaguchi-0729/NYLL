/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationZero
public import Nyll.EtaleHomotopy.Pro.Homotopy.Realization

/-!
# Realization comparison for standard simplices

A simplicial deformation retraction induces homotopy equivalences on
both the simplicial chains and the singular chains of the realization.
This reduces the comparison for the standard simplex to that for a point.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

universe u v s

namespace EtaleHomotopy

variable {X Y : SSet.{u}}

/-- Contract the standard simplex to its first vertex by switching from
the constant vertex to the identity along the ordered interval. -/
noncomputable def standardSimplexContraction (n : ℕ) :
    SSet.Homotopy (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[n] : SSet.{u})) where
  h :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ SSet.stdSimplex.objMk
        ⟨fun i ↦ min (SSet.stdSimplex.asOrderHom x.1 i)
          ((SimplexCategory.diag n).toOrderHom (SSet.stdSimplex.asOrderHom x.2 i)),
          fun _ _ h ↦ min_le_min ((SSet.stdSimplex.asOrderHom x.1).monotone h)
            ((SimplexCategory.diag n).toOrderHom.monotone
              ((SSet.stdSimplex.asOrderHom x.2).monotone h))⟩
      naturality := fun _ _ _ ↦ rfl }
  h₀ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
    exact min_eq_right (Fin.zero_le _)
  h₁ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
    exact min_eq_left (Fin.le_last _)
  rel := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

/-- For the standard point the realization unit is already a simplicial
isomorphism. -/
theorem isIso_realizationUnit_point :
    IsIso (sSetTopAdj.unit.app (Δ[0] : SSet.{u})) := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.ext₀, ?_⟩
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)

variable {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C]
  [CategoryWithHomology C] (R : C)

/-- A simplicial deformation retraction induces a quasi-isomorphism on chains. -/
theorem quasiIso_chainComplexMap_of_deformation {p : X ⟶ Y} {i : Y ⟶ X}
    (h : i ≫ p = 𝟙 Y) (H : SSet.Homotopy (p ≫ i) (𝟙 X)) :
    QuasiIso (SSet.chainComplexMap p R) := by
  refine (quasiIso_iff _).mpr fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_
  change IsIso (SSet.homologyMap p R n)
  refine ⟨SSet.homologyMap i R n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, H.congr_homologyMap, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, h, SSet.homologyMap_id]

/-- Transfer the realization comparison from a simplicial deformation
retract to the original simplicial set. -/
theorem quasiIso_realizationUnit_of_deformation {p : X ⟶ Y} {i : Y ⟶ X}
    (h : i ≫ p = 𝟙 Y) (H : SSet.Homotopy (p ≫ i) (𝟙 X))
    (hY : QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app Y) R)) :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app X) R) := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  let F := (SSet.chainComplexFunctor.{u} C).obj R
  have : QuasiIso (F.map p) := quasiIso_chainComplexMap_of_deformation R h H
  have : QuasiIso (F.map (T.map p)) := by
    refine quasiIso_chainComplexMap_of_deformation R (i := T.map i)
      (by rw [← T.map_comp, h, T.map_id]) ?_
    rw [← T.map_comp, ← T.map_id]
    exact (realizeSimplicialHomotopy H).toSSet
  change QuasiIso (F.map (sSetTopAdj.unit.app X))
  have : QuasiIso (F.map (sSetTopAdj.unit.app Y)) := hY
  rw [← quasiIso_iff_comp_right _ (F.map (T.map p)), ← F.map_comp,
    ← sSetTopAdj.unit.naturality p, F.map_comp]
  exact inferInstanceAs (QuasiIso (F.map p ≫ F.map (sSetTopAdj.unit.app Y)))

/-- The realization unit on each standard simplex induces an isomorphism
in homology in every degree. -/
theorem quasiIso_realizationUnit_stdSimplex (n : ℕ) :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app (Δ[n] : SSet.{u})) R) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let p := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  have : IsIso (sSetTopAdj.unit.app (Δ[0] : SSet.{u})) := isIso_realizationUnit_point
  exact quasiIso_realizationUnit_of_deformation R (p := p) (i := i)
    SSet.stdSimplex.ext₀ (standardSimplexContraction n) (by infer_instance)

/-- The cohomological realization comparison for standard simplices
holds with general coefficients. -/
theorem isIso_realizationCohomologyComparison_stdSimplex {A : Type s} [Category.{v} A]
    [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A] (M : A) (n d : ℕ) :
    IsIso ((realizationCohomologyComparison M n).app (op (Δ[d] : SSet.{u}))) := by
  apply (isIso_simplicialCohomology_map_iff M n (sSetTopAdj.unit.app (Δ[d] : SSet.{u}))).mpr
  have := quasiIso_realizationUnit_stdSimplex (op M) d
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (QuasiIso.quasiIsoAt n)

end EtaleHomotopy
