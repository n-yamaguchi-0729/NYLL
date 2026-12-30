/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Restriction to a closed subscheme and cohomology of the open complement

The exact sequence for the open and closed immersions gives a map to the
cohomology of a direct image. Via the Ext adjunction, it is the actual map
induced by inverse image, by the triangle identity. In particular, vanishing
in a single degree gives injectivity there and surjectivity one degree lower.
-/

public section

universe w w' u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Duality

private theorem mapExt_of_unit_shortExact
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{w} C] [HasExt.{w'} D] [EnoughInjectives D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (A : C) {B K : C} {a : K ⟶ B} {h : a ≫ adj.unit.app B = 0}
    (hs : (ShortComplex.mk a (adj.unit.app B) h).ShortExact) (i : ℕ) :
    (Subsingleton (Ext.{w} A K i) →
      Function.Injective (L.mapExtAddHom A B i : Ext.{w} A B i → Ext.{w'} _ _ i)) ∧
    (Subsingleton (Ext.{w} A K (i + 1)) →
      Function.Surjective (L.mapExtAddHom A B i : Ext.{w} A B i → Ext.{w'} _ _ i)) := by
  have he : (L.mapExtAddHom A B i : Ext.{w} A B i → Ext.{w'} (L.obj A) (L.obj B) i) =
      extMap adj A (L.obj B) i ∘
        (Ext.mk₀ (adj.unit.app B)).postcomp (a := i) (b := i) A (add_zero i) := by
    funext x
    rw [Function.comp_apply, postcomp_apply, extMap_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    exact ((congrArg (fun f : L.obj B ⟶ L.obj B =>
      (x.mapExactFunctor L).comp (Ext.mk₀ f) (add_zero i)) (adj.left_triangle_components B)).trans
        (Ext.comp_mk₀_id _)).symm
  have hb := extMap_bijective adj A (L.obj B) i
  rw [he]
  constructor
  · intro hv
    apply hb.injective.comp
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ A hs x hx
    have hy0 : y = 0 := hv.elim _ _
    rw [hy0, Ext.zero_comp] at hy
    exact hy.symm
  · intro hv
    apply hb.surjective.comp
    intro x
    exact Ext.covariant_sequence_exact₃ A hs x (n₁ := i + 1) rfl (hv.elim _ _)

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- The open-closed sequence controls restriction in the two degrees adjacent
to a vanishing group. For a proper ambient scheme the groups on the left
are compactly supported cohomology of the open complement. -/
theorem restriction_of_openComplement (Λ : Type) [CommRing Λ]
    {X Y U : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] (hij : Set.range j.base = (Set.range i.base)ᶜ)
    (M : EtaleModules.{u, 0} Λ X) (q : ℕ) :
    let A := constantModuleSheaf Λ X.smallEtaleTopology
    let J := (etaleModuleExtensionByZero.{u, 0} Λ j).obj
      ((etaleModuleRestriction.{u, 0} Λ j).obj M)
    (Subsingleton (Ext.{u + 1} A J q) →
      Function.Injective (etaleModuleExtRestriction Λ i M q)) ∧
    (Subsingleton (Ext.{u + 1} A J (q + 1)) →
      Function.Surjective (etaleModuleExtRestriction Λ i M q)) := by
  have : PreservesFiniteLimits (etaleModuleDirectImage.{u, 0} Λ i) := by
    have := (etaleModuleInverseImageAdj.{u, 0} Λ i).rightAdjoint_preservesLimits.{0, 0}
    infer_instance
  obtain ⟨_, hs⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i j hij M
  have h := mapExt_of_unit_shortExact (etaleModuleInverseImageAdj.{u, 0} Λ i)
    (constantModuleSheaf Λ X.smallEtaleTopology) hs q
  have hb := precomp_mk₀_bijective_of_isIso
    (Z := (etaleModuleInverseImage.{u, 0} Λ i).obj M)
    ((etaleModuleInverseImageConstantIso.{u, 0} Λ i).inv.app (ModuleCat.of Λ (ULift.{u + 1} Λ))) q
  exact ⟨fun hv => hb.injective.comp (h.1 hv), fun hv => hb.surjective.comp (h.2 hv)⟩

end EtaleCohomology.Duality
