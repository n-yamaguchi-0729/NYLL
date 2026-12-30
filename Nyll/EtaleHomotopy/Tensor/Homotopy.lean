/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Cylinder
public import Nyll.EtaleHomotopy.Pro.Homotopy.Representatives

/-!
# Homotopy invariance of the étale topological type

Friedlander, Corollary 4.8. A simplicial homotopy of maps of simplicial
schemes induces a map out of the levelwise cylinder of the étale
topological type. At each target stage a single representative of this
map gives a homotopy between representatives of the two endpoint maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace ProSSet

variable {A B : ProSSet.{u}}

/-- A homotopy through a map from the levelwise simplicial cylinder. -/
structure CylinderHomotopy (f g : A ⟶ B) where
  /-- The map defined on the cylinder. -/
  h : (times Δ[1]).obj A ⟶ B
  /-- Restriction to the first endpoint. -/
  h₀ : cylinderEndpoint A 0 ≫ h = f
  /-- Restriction to the second endpoint. -/
  h₁ : cylinderEndpoint A 1 ≫ h = g

/-- A single representative of the cylinder map determines compatible
choices of the two maps at the given target stage. -/
theorem CylinderHomotopy.representatives {f g : A ⟶ B} (H : CylinderHomotopy f g) :
    HomotopicRepresentatives f g := by
  intro j
  obtain ⟨i, h, e⟩ := H.h.exists_stage j
  refine ⟨i, SSet.ι₀ ≫ h, SSet.ι₁ ≫ h, ?_, ?_, ⟨{
    h := h
    h₀ := rfl
    h₁ := rfl
    rel := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact False.elim x.1.property }⟩⟩
  · rw [← H.h₀, Pro.comp_app, ← e]
    rfl
  · rw [← H.h₁, Pro.comp_app, ← e]
    rfl

end ProSSet

variable {P : PointFamily.{u}} {X Y : P.Base} {f g : X ⟶ Y}
  (H : tensorBase X Δ[1] ⟶ Y)
  (h₀ : tensorBaseEndpoint X 0 ≫ H = f)
  (h₁ : tensorBaseEndpoint X 1 ≫ H = g)

/-- The cylinder homotopy induced on étale topological types by a
simplicial homotopy of maps of admissible bases. -/
def etaleTypeHomotopy :
    ProSSet.CylinderHomotopy (etaleTypeMap f) (etaleTypeMap g) where
  h := (etaleSimplexIso X 1).inv ≫ etaleTypeMap H
  h₀ := by rw [etaleSimplexIso_inv_endpoint_assoc, ← etaleTypeMap_comp, h₀]
  h₁ := by rw [etaleSimplexIso_inv_endpoint_assoc, ← etaleTypeMap_comp, h₁]

include h₀ h₁ in
/-- Friedlander, Corollary 4.8. Simplicially homotopic maps induce
equal maps in the pro-category of homotopy types. -/
theorem etaleTypeMap_eq_of_homotopy :
    ProSSet.toProHoSSet.map (etaleTypeMap f) = ProSSet.toProHoSSet.map (etaleTypeMap g) :=
  (etaleTypeHomotopy H h₀ h₁).representatives.map_eq

end EtaleHomotopy
