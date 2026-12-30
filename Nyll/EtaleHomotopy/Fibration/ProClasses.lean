/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedGroups
public import Nyll.EtaleHomotopy.Fibration.PointedDiagram

/-!
# Classification of pointed principal fibrations by the fundamental pro-group

Friedlander, Proposition 5.6. Descent from homomorphisms defined at a
single stage is compatible with the transition maps. Cofilteredness gives
injectivity, and the covering condition on vertices gives surjectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u w v

namespace EtaleHomotopy.PointedHR

open PointedFibration

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} [LocallyNoetherianLevels X] [PreconnectedSpace T]
  [(components.obj X).IsPreconnected] {I : Type w} [Category.{v} I] [IsCofiltered I]
  (t : T) (D : I ⥤ PointedHR x)

/-- The class of a representation pulled back to a finer stage is unchanged. -/
theorem classEquiv_symm_refine {U V : PointedHR x} (a : V ⟶ U)
    (ρ : (groups x t).obj U ⟶ GrpCat.of G) :
    ((classEquiv t G V).symm ((groups x t).map a ≫ ρ)).val =
      ((classEquiv t G U).symm ρ).val := by
  have h := classEquiv_refine t a ((classEquiv t G U).symm ρ)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, Equiv.symm_apply_apply]

/-- Associate a pointed fibration to a homomorphism represented at an arbitrary stage. -/
def toClass : (groupSystem t D).To (GrpCat.of G) → Classes G x :=
  (groupSystem t D).desc
    (fun i ρ ↦ ((classEquiv t G (D.obj i)).symm ρ).val)
    (fun a ρ ↦ classEquiv_symm_refine t (D.map a) ρ)

/-- A stage representation is sent to the underlying class, forgetting the trivialization. -/
theorem toClass_stage (i : I) (q : trivialClasses G (D.obj i).as) :
    toClass t D ((groupSystem t D).stage i (classEquiv t G (D.obj i) q)) = q.val :=
  congrArg Subtype.val ((classEquiv t G (D.obj i)).symm_apply_apply q)

/-- At a common refinement, equal pointed classes give equal representations. -/
theorem toClass_injective : Function.Injective (toClass (G := G) t D) := by
  intro r s h
  obtain ⟨i, f, rfl⟩ := (groupSystem t D).exists_stage r
  obtain ⟨j, g, rfl⟩ := (groupSystem t D).exists_stage s
  obtain ⟨k, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  refine (groupSystem t D).stage_eq_iff.mpr ⟨k, a, b, ?_⟩
  apply (classEquiv t G (D.obj k)).symm.injective
  exact Subtype.ext ((classEquiv_symm_refine t (D.map a) f).trans
    (h.trans (classEquiv_symm_refine t (D.map b) g).symm))

variable (hD : PointedHypercover.CoversVertices (fun i ↦ (D.obj i).as))

include hD in
/-- Every pointed fibration is trivial at some stage of the family. -/
theorem toClass_surjective : Function.Surjective (toClass (G := G) t D) := by
  intro q
  obtain ⟨P, rfl⟩ := Quotient.exists_rep q
  obtain ⟨i, hi⟩ := hD.exists_trivialOver P
  let c : trivialClasses G (D.obj i).as := ⟨P.isoClass, (isoClass_mem_iff _ _).mpr hi⟩
  exact ⟨_, toClass_stage t D i c⟩

/-- Classification of pointed principal fibrations by homomorphisms to a constant group. -/
def classification (G : Type u) [Group G] :
    (groupSystem t D ⟶ (Pro.const _).obj (GrpCat.of G)) ≃ Classes G x :=
  (Pro.toConstEquiv _ _).trans
    (Equiv.ofBijective (toClass t D) ⟨toClass_injective t D, toClass_surjective t D hD⟩)

/-- Compute the classification on a representative at any prescribed stage. -/
theorem classification_stage (i : I) (q : trivialClasses G (D.obj i).as) :
    classification t D hD G
      ((Pro.toConstEquiv _ _).symm ((groupSystem t D).stage i (classEquiv t G (D.obj i) q))) =
        q.val := by
  unfold classification
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact toClass_stage t D i q

end EtaleHomotopy.PointedHR
