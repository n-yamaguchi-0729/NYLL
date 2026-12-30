/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedGroupIso
public import Nyll.EtaleHomotopy.Fibration.ProClasses
public import Nyll.EtaleHomotopy.Pro.Detection
public import Nyll.EtaleHomotopy.Pro.Projection

/-!
# Restricting the pointed system without changing its fundamental pro-group

Friedlander, Corollary 5.7. A cofiltered family of pointed hypercovers
that refines all étale covers of the vertices computes the same pointed
principal fibrations. Testing against all constant groups proves that
the actual restriction morphism induces an isomorphism on π₁.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u w v

namespace EtaleHomotopy.PointedHR

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} [LocallyNoetherianLevels X] [PreconnectedSpace T]
  [(components.obj X).IsPreconnected] (t : T)

section

variable {I J : Type w} [Category.{v} I] [Category.{v} J] [IsCofiltered I] [IsCofiltered J]
  (D : I ⥤ PointedHR x) (a : J ⥤ I)

/-- Restrict the fundamental group diagram to a smaller family. -/
def groupRestriction : groupSystem t D ⟶ groupSystem t (a ⋙ D) :=
  (groupSystem t D).reindexHom a

/-- Reindexing a representation does not change the pointed fibration class. -/
theorem toClass_reindex (ρ : (groupSystem t (a ⋙ D)).To (GrpCat.of G)) :
    toClass t D (((groupSystem t D).reindexHom a).pull ρ) = toClass t (a ⋙ D) ρ := by
  obtain ⟨j, f, rfl⟩ := (groupSystem t (a ⋙ D)).exists_stage ρ
  change toClass t D ((groupSystem t D).stage (a.obj j) (𝟙 _ ≫ f)) = _
  erw [Category.id_comp]
  rfl

variable (ha : PointedHypercover.CoversVertices (fun j ↦ (D.obj (a.obj j)).as))

/-- Naturality of the classification under a change of indexing family. -/
theorem classification_reindex
    (hD : PointedHypercover.CoversVertices (fun i ↦ (D.obj i).as))
    (ρ : groupSystem t (a ⋙ D) ⟶ (Pro.const _).obj (GrpCat.of G)) :
    classification t D hD G ((groupSystem t D).reindexHom a ≫ ρ) =
      classification t (a ⋙ D) ha G ρ :=
  toClass_reindex t D a (Pro.toConstEquiv _ _ ρ)

include ha in
/-- A family covering the vertices gives an isomorphism of fundamental pro-groups. -/
theorem isIso_groupSystem_reindex :
    IsIso (groupRestriction t D a) := by
  rw [Pro.isIso_iff_bijective_toConst]
  intro H
  have hD : PointedHypercover.CoversVertices (fun i ↦ (D.obj i).as) :=
    PointedHypercover.CoversVertices.of_comp _ a.obj ha
  let e := classification t D hD H
  let e' := classification t (a ⋙ D) ha H
  refine (e.bijective.of_comp_iff' _).mp ?_
  have eq : e ∘ (fun ρ : groupSystem t (a ⋙ D) ⟶ (Pro.const _).obj H ↦
      groupRestriction t D a ≫ ρ) = e' :=
    funext fun ρ ↦ classification_reindex t D a ha hD ρ
  exact eq.symm ▸ e'.bijective

end

/-- Corollary 5.7 for the pointed pro-homotopy type and any cofiltered
indexing functor satisfying the vertex covering condition. -/
theorem isIso_π₁_reindex {I : Type (u + 1)} [Category.{u + 1} I] [IsCofiltered I]
    (D : I ⥤ PointedHR x)
    (hD : PointedHypercover.CoversVertices (fun i ↦ (D.obj i).as)) :
    IsIso (homotopyProπ₁.map ((proType x t).reindexHom D)) := by
  have : IsIso (homotopyProπ₁.map ((proType x t).reindexHom D) ≫ (proGroupIso t D).hom) := by
    rw [proGroupIso_reindex]
    exact IsIso.comp_isIso' (proGroupIso t (𝟭 (PointedHR x))).isIso_hom
      (isIso_groupSystem_reindex t (𝟭 (PointedHR x)) D hD)
  let e : homotopyProπ₁.obj ((proType x t).reindex D) ≅ groupSystem t D := proGroupIso t D
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (homotopyProπ₁.map ((proType x t).reindexHom D)) e.hom e.isIso_hom this

end EtaleHomotopy.PointedHR
