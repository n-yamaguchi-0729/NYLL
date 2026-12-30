/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.ProjectiveRestriction
import Nyll.GaloisCohomology.Topology.ContinuousModuleExactness

/-! # Assembling the scalar lift and the projective obstruction over a finite tame quotient -/

public section
noncomputable section

namespace JannsenWingberg.AbelianExtension

open CategoryTheory ContinuousCohomology TopRep
open scoped IsMulCommutative MonoidAlgebra

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "ι" U:arg => ProCGroups.ContinuousMonoidHom.subtype (OpenSubgroup.toSubgroup U)

private theorem openRestriction_map_coeff (U : OpenSubgroup G) {X Z : TopRep.{u} ℤ G}
    (f : X ⟶ Z) (x : continuousCohomology 2 X) :
    openRestriction Z U 2 (map (ContinuousMonoidHom.id G) f 2 x) =
      map (ContinuousMonoidHom.id (↥U.toSubgroup)) ((resFunctor (ι U).toMonoidHom).map f) 2
        (openRestriction X U 2 x) := by
  let m := (resFunctor (ι U).toMonoidHom).map f
  exact (map_comp_eq_apply (ContinuousMonoidHom.id G) (ι U) (ι U) f (𝟙 _) m
    (fun _ => rfl) (fun _ => rfl) 2 x).trans
      (map_comp_eq_apply (ι U) (ContinuousMonoidHom.id (↥U.toSubgroup)) (ι U) (𝟙 _) m m
        (fun _ => rfl) (fun _ => rfl) 2 x).symm

variable [CompactSpace G]

/-- A global lift to the scalar pushout and a local lift to the full extension
give a global lift when the remaining coefficient is a projective complement
over the finite quotient by the open subgroup. -/
theorem exists_lift_of_scalarLift_of_projectiveComplement
    {E E' Q : Type u} [Group E] [TopologicalSpace E] [DiscreteTopology E]
    [Group E'] [TopologicalSpace E'] [DiscreteTopology E']
    [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (q : E →ₜ* Q) [IsMulCommutative q.toMonoidHom.ker]
    (q' : E' →ₜ* Q) [IsMulCommutative q'.toMonoidHom.ker]
    (f : E →ₜ* E') (hf : ∀ e, q' (f e) = q e) (s : Q → E) (hs : ∀ x, q (s x) = x)
    (r : G →ₜ* Q) (U : OpenSubgroup G)
    (hScalar : ∃ g : G →ₜ* E', q'.comp g = r)
    (hLocal : ∃ g : U.toSubgroup →ₜ* E, q.comp g = r.comp (ι U))
    {Δ : Type u} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [Finite Δ]
    (κ : G →ₜ* Δ) (hκ : Function.Surjective κ) (hU : U.toSubgroup = κ.toMonoidHom.ker)
    {R : Type v} [CommRing R] (C : TopRep.{u} ℤ G) [DiscreteTopology C] [Module R C]
    (ρ : Representation R Δ C) [Module.Projective R[Δ] ρ.asModule]
    (hC : ∀ g c, C.ρ g c = ρ (κ g) c) :
    let t := f ∘ s
    let ht : ∀ x, q' (t x) = x := fun x => (hf (s x)).trans (hs x)
    let X := TopRep.res r.toMonoidHom (coefficient.{u} q s hs)
    let Y := TopRep.res r.toMonoidHom (coefficient.{u} q' t ht)
    let m : X ⟶ Y := (TopRep.resFunctor r.toMonoidHom).map
      (coefficientMap q s hs q' t ht f hf (fun _ => rfl))
    ∀ (i : Y ⟶ X) (c : X ⟶ C) (j : C ⟶ X), m ≫ i + c ≫ j = 𝟙 X →
      ∃ g : G →ₜ* E, q.comp g = r := by
  intro t ht X Y m i c j hSplit
  let I := ContinuousMonoidHom.id G
  let b : continuousCohomology 2 X := pullbackClass q s hs r
  apply (exists_lift_iff_extensionClass_eq_zero q s hs r).2
  change b = 0
  have hS : map I m 2 b = 0 :=
    (map_restricted_extensionClass q s hs r q' t ht f hf (fun _ => rfl)).trans
      ((exists_lift_iff_extensionClass_eq_zero q' t ht r).1 hScalar)
  have hL : openRestriction X U 2 b = 0 :=
    (openRestriction_pullbackClass q s hs r U).trans
      ((exists_lift_iff_extensionClass_eq_zero q s hs (r.comp (ι U))).1 hLocal)
  have hP : map I c 2 b = 0 := by
    apply openRestriction_two_injective_of_projective U κ hκ hU C ρ hC
    rw [map_zero, openRestriction_map_coeff U c b, hL, map_zero]
  calc
    b = map I (𝟙 X) 2 b := (ConcreteCategory.congr_hom (map_id X 2) b).symm
    _ = map I ((m ≫ i) + (c ≫ j)) 2 b := by rw [hSplit]
    _ = map I (m ≫ i) 2 b + map I (c ≫ j) 2 b :=
      continuousCohomology_map_add_apply (m ≫ i) (c ≫ j) 2 b
    _ = map I i 2 (map I m 2 b) + map I j 2 (map I c 2 b) := by
      rw [← map_id_comp_apply X Y m i, ← map_id_comp_apply X C c j]
    _ = 0 := by rw [hS, hP, map_zero, map_zero, add_zero]

end JannsenWingberg.AbelianExtension
