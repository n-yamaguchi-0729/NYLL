/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ComponentCohomologyPullback
public import Nyll.EtaleCohomology.Classical.InvertiblePullback
public import Nyll.EtaleCohomology.Lefschetz.CupPower
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleRestriction
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks

/-!
# The Lefschetz operator on disconnected smooth schemes

The reduced components are open and closed. Their inclusions induce
the componentwise decomposition in each degree, including degree two.
This defines the rational first Chern class also on a disconnected
smooth proper scheme. The empty scheme corresponds to an empty product.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules TopologicalSpace
open EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {ℓ : ℕ} [Fact ℓ.Prime]

local notation "j" => (fun Z : irreducibleComponents X =>
  X.reducedIrreducibleComponentι Z.val Z.property)

-- Identify the étale object and its underlying component before
-- specializing the coefficient functor. This keeps the coercion on schemes
-- separate from the change of coordinates on cohomology.
private theorem component_restriction_bijective [IsNoetherian X]
    (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (H : Scheme.{u} → Type*) (r : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → H X → H Y)
    (e : H X → ∀ Z, H (reducedIrreducibleComponentEtale X hdom Z).left)
    (he : Function.Bijective e)
    (hm : ∀ x Z, e x Z = r (reducedIrreducibleComponentEtale X hdom Z).hom x) :
    Function.Bijective (fun (x : H X) (Z : irreducibleComponents X) => r (j Z) x) :=
  (congrArg Function.Bijective
    (show e = fun x Z => r (j Z) x from funext fun x => funext (hm x))).mp he

/-- Restriction to the original reduced component inclusions is a bijection
in every degree. In particular, the values on the components can be
specified independently, including for an empty component family. -/
theorem bijective_component_restriction [IsNoetherian X]
    (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x)) (a : ℕ) :
    Function.Bijective (fun (x : rationalEllAdicCohomology ℓ X a)
      (Z : irreducibleComponents X) => rationalEllAdicCohomologyPullback ℓ (j Z) a x) := by
  exact component_restriction_bijective hdom (fun T => ↥(rationalEllAdicCohomology ℓ T a))
    (fun {_} f x => rationalEllAdicCohomologyPullback ℓ f a x)
    (rationalEllAdicComponentCohomologyEquiv X hdom ℓ a)
    (rationalEllAdicComponentCohomologyEquiv X hdom ℓ a).bijective
    (rationalEllAdicComponentCohomologyEquiv_eq_pullback X hdom ℓ a)

/-- Bijectivity can be tested on the original inclusions of the reduced
components. This works for any degree-two class. -/
theorem bijective_lefschetzMap_of_components [IsNoetherian X]
    (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (η : rationalEllAdicCohomology ℓ X 2) (n i : ℕ) (hi : i ≤ n)
    (h : ∀ Z : irreducibleComponents X, Function.Bijective
      (lefschetzMap (rationalEllAdicCohomologyPullback ℓ (j Z) 2 η) n i hi)) :
    Function.Bijective (lefschetzMap η n i hi) := by
  let r (a : ℕ) (x : rationalEllAdicCohomology ℓ X a) (Z : irreducibleComponents X) :=
    rationalEllAdicCohomologyPullback ℓ (j Z) a x
  let g (Z : irreducibleComponents X) :=
    ⇑(cupPower (rationalEllAdicCohomologyPullback ℓ (j Z) 2 η) (n - i) i)
  have hg (Z : irreducibleComponents X) : Function.Bijective (g Z) :=
    (bijective_lefschetzMap_iff _ n i hi).mp (h Z)
  have hr (a : ℕ) : Function.Bijective (r a) :=
    bijective_component_restriction (ℓ := ℓ) hdom a
  have hc : r (n - i + 2 * i) ∘ ⇑(cupPower η (n - i) i) = Pi.map g ∘ r (n - i) :=
    funext fun x => funext fun Z => pullback_cupPower η (n - i) i (j Z) x
  refine (bijective_lefschetzMap_iff η n i hi).mpr
    ((Function.Bijective.of_comp_iff' (hr (n - i + 2 * i)) _).mp ?_)
  exact (congrArg Function.Bijective hc).mpr
    ((Function.Bijective.piMap hg).comp (hr (n - i)))

variable (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (hℓ : IsUnit (ℓ : k))
    {L : X.Modules} (hL : IsInvertible L)


include p in
omit [IsAlgClosed k] [Smooth p] in
/-- A scheme proper over a field is Noetherian. -/
theorem noetherian_of_proper_over_field : IsNoetherian X := by
  have : CompactSpace X := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ isCompact_univ⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact ⟨⟩

/-- The rational first Chern class in geometric coordinates, defined by
its restrictions to the reduced irreducible components. -/
def rationalSmoothCycleClass : rationalEllAdicCohomology ℓ X 2 := by
  have : IsNoetherian X := noetherian_of_proper_over_field p
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  exact (Equiv.ofBijective _ (bijective_component_restriction (ℓ := ℓ) hd 2)).symm
    (fun Z => rationalInvertibleModuleCycleClass (j Z ≫ p) ℓ hℓ (hL.pullback (j Z)))

/-- The original inclusion of any component recovers the usual
invertible-module cycle class there. -/
theorem rationalSmoothCycleClass_component (Z : irreducibleComponents X) :
    rationalEllAdicCohomologyPullback ℓ (j Z) 2 (rationalSmoothCycleClass p hℓ hL) =
      rationalInvertibleModuleCycleClass (j Z ≫ p) ℓ hℓ (hL.pullback (j Z)) := by
  have : IsNoetherian X := noetherian_of_proper_over_field p
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  let e := Equiv.ofBijective _ (bijective_component_restriction (ℓ := ℓ) hd 2)
  exact congrFun (e.apply_symm_apply
    (fun T => rationalInvertibleModuleCycleClass (j T ≫ p) ℓ hℓ (hL.pullback (j T)))) Z

/-- Compatibility with the Kummer definition on an integral scheme. -/
theorem rationalSmoothCycleClass_eq [IsIntegral X] :
    rationalSmoothCycleClass p hℓ hL = rationalInvertibleModuleCycleClass p ℓ hℓ hL := by
  have : IsNoetherian X := noetherian_of_proper_over_field p
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  apply (bijective_component_restriction (ℓ := ℓ) hd 2).1
  funext Z
  exact (rationalSmoothCycleClass_component p hℓ hL Z).trans
    (rationalInvertibleModuleCycleClass_pullback (j Z) hL p ℓ hℓ).symm

/-- Reduction from all smooth proper schemes of pure dimension to
integral ones, with ampleness and the exponent unchanged. -/
theorem bijective_lefschetzMap_of_integral (n i : ℕ) (hi : i ≤ n)
    [SmoothOfRelativeDimension n p] (ha : @IsAmple X L hL.stacksLine)
    (H : ∀ {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [IsProper q]
      [SmoothOfRelativeDimension n q] {M : Y.Modules} (hM : IsInvertible M),
      @IsAmple Y M hM.stacksLine →
        Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass q ℓ hℓ hM) n i hi)) :
    Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hℓ hL) n i hi) := by
  have : IsNoetherian X := noetherian_of_proper_over_field p
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  have hrest {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ X)
      [IsOpenImmersion f] [IsClosedImmersion f] (ξ : rationalEllAdicCohomology ℓ Y 2)
      (hξ : ξ = rationalInvertibleModuleCycleClass (f ≫ p) ℓ hℓ (hL.pullback f)) :
      Function.Bijective (lefschetzMap ξ n i hi) := by
    have : SmoothOfRelativeDimension n (f ≫ p) := by rw [← zero_add n]; infer_instance
    rw [hξ]
    exact H (f ≫ p) (hL.pullback f) (hL.isAmple_pullback_of_isClosedImmersion ha f)
  apply bijective_lefschetzMap_of_components hd
  intro Z
  have : IsOpenImmersion (j Z) :=
    X.reducedIrreducibleComponentι_isOpenImmersion hd Z.val Z.property
  exact hrest (j Z) _ (rationalSmoothCycleClass_component p hℓ hL Z)

end EtaleCohomology.Lefschetz
