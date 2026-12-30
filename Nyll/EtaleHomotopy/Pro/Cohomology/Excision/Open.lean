/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.TwoSetsPushout

/-!
# Excision for open neighborhoods

Integral singular chains satisfy excision for the square given by an
open neighborhood and its inverse image, when the map is a homeomorphism
over a complementary open set. We compare each side with the small
chains of its two-set cover.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.Excision

open Subdivision

variable {X Y : TopCat.{u}} {U : Set X} {O : Set Y} (f : X ⟶ Y)
  (hU : Set.MapsTo f U O)

/-- The square of a map of spaces and its restriction to subspaces. -/
theorem subspaceSquare : CommSq (inclusion U) (subspaceMap f hU) f (inclusion O) :=
  ⟨rfl⟩

/-- Singular chains satisfy excision across an open cover if the map
is a homeomorphism over the second open set. -/
theorem open_excision (hpre : ∀ x, f x ∈ O → x ∈ U) (hO : IsOpen O)
    (V : Set Y) (hV : IsOpen V) (hcover : ∀ y, y ∈ O ∨ y ∈ V)
    (g : TopCat.of V ⟶ X) (hfg : ∀ y, f (g y) = y.val) (hinj : Set.InjOn f (f ⁻¹' V)) :
    IntegralExcision ((subspaceSquare f hU).map TopCat.toSSet) := by
  have hopen : IsOpen U := by
    rw [show U = f ⁻¹' O from Set.ext fun x ↦ ⟨fun hx ↦ hU hx, hpre x⟩]
    exact hO.preimage f.hom.continuous
  have hcover' : ∀ x, x ∈ U ∨ x ∈ f ⁻¹' V :=
    fun x ↦ (hcover (f x)).imp (hpre x) id
  have hV' : Set.MapsTo f (f ⁻¹' V) V := fun _ hx ↦ hx
  have sq := (twoSets_pushout f hU hV' hpre g
    (fun y ↦ show f (g y) ∈ V by rw [hfg]; exact y.property) hfg hinj).flip
  have := mono_first U (f ⁻¹' V)
  have := mono_inclusion U
  exact (quasiIso_iff_integralExcision sq ((subspaceSquare f hU).map TopCat.toSSet)
    (𝟙 _) (twoSets U (f ⁻¹' V)).ι (𝟙 _) (twoSets O V).ι
    (by rw [Category.id_comp, first_ι])
    (by rw [Category.id_comp, Category.comp_id])
    (twoSetsMap_ι f hU hV').symm
    (by rw [Category.id_comp, first_ι])
    inferInstance
    (quasiIso_twoSets _ _ hopen (hV.preimage f.hom.continuous) hcover')
    inferInstance).mp (quasiIso_twoSets O V hO hV hcover)

end EtaleHomotopy.Excision
