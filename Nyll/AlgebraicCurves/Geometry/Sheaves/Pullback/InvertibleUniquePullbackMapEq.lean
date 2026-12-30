/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleBijectivePresheafMapInf
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection

import Nyll.SchemeTheory.Modules.OpenImmersionUnit

/-! # Extension of morphisms of line bundles across a codimension-two complement -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

/-- Restriction to the intersection is bijective by normality. On the intersection
the open immersion unit is already bijective, and its inverse image is unchanged. -/
private theorem extensionUnit {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {M : X.Modules} (line : IsInvertible M) :
    IsIso ((pullbackPushforwardAdjunction U.ι).unit.app M) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let i : V ⊓ U ≤ V := inf_le_left
  let j := homOfLE (U.ι.preimage_mono i)
  have eq : U.ι ⁻¹ᵁ (V ⊓ U) = U.ι ⁻¹ᵁ V :=
    le_antisymm (U.ι.preimage_mono i) (fun x hx => ⟨hx, x.property⟩)
  have : IsIso j := by
    rw [Subsingleton.elim j (eqToHom eq)]
    infer_instance
  let N := (Scheme.Modules.pullback U.ι).obj M
  have bottom := ConcreteCategory.bijective_of_isIso (N.presheaf.map j.op)
  have top := bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk V U
    (fun x _ => hX x) (fun x _ => hU x) line
  have right := bijective_unit_app_of_le_opensRange U.ι M (V ⊓ U)
    (inf_le_right.trans U.opensRange_ι.ge)
  change Function.Bijective (fun s : Γ(M, V) => pullbackLocalSection U.ι s)
  rw [← Function.Bijective.of_comp_iff' bottom]
  have square : (N.presheaf.map j.op) ∘ (fun s : Γ(M, V) => pullbackLocalSection U.ι s) =
      (fun s : Γ(M, V ⊓ U) => pullbackLocalSection U.ι s) ∘ M.presheaf.map (homOfLE i).op :=
    funext fun s => map_homOfLE_pullbackLocalSection U.ι i s
  rw [square]
  exact right.comp top

theorem existsUnique_pullback_map_eq_of_isIntegrallyClosed_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {L L' : X.Modules} (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (φ : (Scheme.Modules.pullback U.ι).obj L ⟶ (Scheme.Modules.pullback U.ι).obj L') :
    (∃! ψ : L ⟶ L', (Scheme.Modules.pullback U.ι).map ψ = φ) ∧
      ∀ ψ : L ⟶ L', (Scheme.Modules.pullback U.ι).map ψ = φ → IsIso φ → IsIso ψ := by
  let adj := pullbackPushforwardAdjunction U.ι
  have : IsIso (adj.unit.app L') := extensionUnit hX U hU hL'
  let lift := adj.unit.app L ≫ (Scheme.Modules.pushforward U.ι).map φ ≫ inv (adj.unit.app L')
  have criterion (ψ : L ⟶ L') : (Scheme.Modules.pullback U.ι).map ψ = φ ↔ ψ = lift := by
    unfold lift
    rw [← (adj.homEquiv L ((Scheme.Modules.pullback U.ι).obj L')).injective.eq_iff,
      Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← Category.assoc, IsIso.eq_comp_inv]
    exact iff_of_eq (congrArg (· = adj.unit.app L ≫ (Scheme.Modules.pushforward U.ι).map φ)
      (adj.unit.naturality ψ).symm)
  refine ⟨⟨lift, (criterion lift).mpr rfl, fun ψ h => (criterion ψ).mp h⟩, ?_⟩
  intro ψ h iso
  have : IsIso (adj.unit.app L) := extensionUnit hX U hU hL
  rw [(criterion ψ).mp h]
  dsimp only [lift]
  infer_instance

end AlgebraicGeometry.Scheme.Modules.IsInvertible
