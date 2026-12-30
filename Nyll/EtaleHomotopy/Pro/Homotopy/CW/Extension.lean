/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Extend
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Lifting

/-!
# Homotopy extension along a realized monomorphism

Evaluation at zero on paths which end in a subspace turns deformation
into the subspace into a lifting problem. The simplex extension lemma
therefore implies the corresponding result for any pair of simplicial
sets. Taking the subspace to be the whole space gives ordinary homotopy
extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

variable {Z : TopCat.{u}} (S : Set Z)

/-- Paths ending in a prescribed subspace. -/
def endingIn : TopCat.{u} := TopCat.of {p : C(I, Z) // p 1 ∈ S}

/-- The starting point of a path ending in the subspace. -/
def start : endingIn S ⟶ Z :=
  TopCat.ofHom ⟨fun p ↦ p.val 0, by fun_prop⟩

variable {S} {A B : SSet.{u}} (i : A ⟶ B) [Mono i]

/-- Lifts against realized simplicial monomorphisms for these path spaces. -/
theorem start_lifting (hS : Compressible S) :
    HasLiftingProperty (SSet.toTop.map i) (start S) := by
  apply lifting
  intro n
  refine ⟨fun {H f} sq ↦ ?_⟩
  let H' : C(Cell.shell n, C(I, Z)) :=
    ⟨fun a ↦ (H a).val, continuous_subtypeVal.comp H.hom.continuous⟩
  obtain ⟨G, hG, hG', hG''⟩ := boundary_extend hS n f.hom H'
    (fun a ↦ ConcreteCategory.congr_hom sq.w a) (fun a ↦ (H a).property)
  let L : Cell.ambient n ⟶ endingIn S :=
    TopCat.ofHom ⟨fun x ↦ ⟨G x, hG'' x⟩, G.continuous.subtype_mk _⟩
  exact ⟨⟨L, ConcreteCategory.hom_ext _ _ (fun a ↦ Subtype.ext (hG' a)),
    ConcreteCategory.hom_ext _ _ hG⟩⟩

/-- Extend a deformation into the subspace, keeping the entire prescribed
homotopy on the realized subcomplex. -/
theorem extend_into (hS : Compressible S) (f : C(|B|, Z)) (H : C(|A|, C(I, Z)))
    (h : ∀ a, H a 0 = f (SSet.toTop.map i a)) (hH : ∀ a, H a 1 ∈ S) :
    ∃ G : C(|B|, C(I, Z)), (∀ x, G x 0 = f x) ∧
      (∀ a, G (SSet.toTop.map i a) = H a) ∧ ∀ x, G x 1 ∈ S := by
  let H' : |A| ⟶ endingIn S :=
    TopCat.ofHom ⟨fun a ↦ ⟨H a, hH a⟩, H.continuous.subtype_mk _⟩
  have sq : CommSq H' (SSet.toTop.map i) (start S) (TopCat.ofHom f) :=
    ⟨ConcreteCategory.hom_ext _ _ h⟩
  have := start_lifting i hS
  exact ⟨⟨fun x ↦ (sq.lift x).val, continuous_subtypeVal.comp sq.lift.hom.continuous⟩,
    fun x ↦ ConcreteCategory.congr_hom sq.fac_right x,
    fun a ↦ congrArg Subtype.val (ConcreteCategory.congr_hom sq.fac_left a),
    fun x ↦ (sq.lift x).property⟩

/-- The homotopy extension property of a realized monomorphism. -/
theorem extend (f : C(|B|, Z)) (H : C(|A|, C(I, Z)))
    (h : ∀ a, H a 0 = f (SSet.toTop.map i a)) :
    ∃ G : C(|B|, C(I, Z)), (∀ x, G x 0 = f x) ∧ ∀ a, G (SSet.toTop.map i a) = H a := by
  have hS : Compressible (Set.univ : Set Z) :=
    fun _ _ ↦ ⟨⟨fun z ↦ ContinuousMap.const I z, by fun_prop⟩,
      fun _ ↦ rfl, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  obtain ⟨G, hG, hG', _⟩ := extend_into i hS f H h (fun _ ↦ trivial)
  exact ⟨G, hG, hG'⟩

end EtaleHomotopy.CW
