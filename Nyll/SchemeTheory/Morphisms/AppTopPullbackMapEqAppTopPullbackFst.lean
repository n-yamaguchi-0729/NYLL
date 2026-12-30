/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
import StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerQuotientSections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.ArtinReesChain

/-!
# Approximation of global sections over a proper scheme

Use the stabilized image in degree zero of Stacks, Tag 02OB. The comparison
with sections on the closed subschemes respects both the transition maps
and restriction from the whole scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions

namespace AlgebraicGeometry

universe u

private theorem lift_section_of_range {X : Scheme.{u}} {M N Q : X.Modules}
    (d : M ⟶ Q) (p : N ⟶ Q)
    (h : LinearMap.range (((moduleGlobalSections X).rightDerived 0).map d).hom =
      LinearMap.range (((moduleGlobalSections X).rightDerived 0).map p).hom)
    (t : Γ(M, (⊤ : X.Opens))) : ∃ a : Γ(N, (⊤ : X.Opens)), d.app ⊤ t = p.app ⊤ a := by
  let e := moduleGlobalSectionsRightDerivedZeroIso X
  let x := (e.inv.app M).hom t
  have hx : (e.hom.app M).hom x = t := (e.app M).inv_hom_id_apply t
  have hr : (((moduleGlobalSections X).rightDerived 0).map d).hom x ∈
      LinearMap.range (((moduleGlobalSections X).rightDerived 0).map p).hom := by
    rw [← h]
    exact LinearMap.mem_range.mpr ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hr
  refine ⟨(e.hom.app N).hom a, ?_⟩
  have nat {B : X.Modules} (φ : B ⟶ Q) (v : ↥(((moduleGlobalSections X).rightDerived 0).obj B)) :
      (e.hom.app Q).hom ((((moduleGlobalSections X).rightDerived 0).map φ).hom v) =
        φ.app ⊤ ((e.hom.app B).hom v) :=
    NatTrans.naturality_apply e.hom φ v
  rw [← hx, ← nat d, ← nat p, ha]

private theorem lift_subscheme_section {X : Scheme.{u}} (J : X.IdealSheafData)
    {n m : ℕ} (h : n ≤ m)
    (heq : LinearMap.range (((moduleGlobalSections X).rightDerived 0).map
        (idealPowerQuotientDrop J h (Scheme.unitModule X))).hom =
      LinearMap.range (((moduleGlobalSections X).rightDerived 0).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple J n (Scheme.unitModule X)).ι)).hom)
    (t : Γ((J ^ m).subscheme, ⊤)) :
    ∃ a : Γ(X, ⊤), (idealPowerSubschemeInclusion J h).appTop t =
      (J ^ n).subschemeι.appTop a := by
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso
    (idealPowerQuotientSubschemeSectionsIso J m).hom).surjective t
  change (idealPowerQuotientSubschemeIso J m).hom.app ⊤ w = t at hw
  obtain ⟨a, ha⟩ := lift_section_of_range
    (idealPowerQuotientDrop J h (Scheme.unitModule X))
    (cokernel.π (C := X.Modules) (idealPowerMultiple J n (Scheme.unitModule X)).ι) heq w
  refine ⟨a, ?_⟩
  erw [← hw, ← idealPowerQuotientSubschemeSectionsIso_hom_app_top_drop J h w, ha,
    idealPowerQuotientSubschemeSectionsIso_hom_app_top_π]

private theorem comparison_fst (A : Type u) [CommRing A] {P : Scheme.{u}}
    (q : P ⟶ Spec (CommRingCat.of A)) (I : Ideal A) (n : ℕ) :
    (idealPowerSubschemeIsoPullback A q I n).hom ≫
      pullback.fst q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))) =
      (baseIdealSheaf A I q ^ n).subschemeι := by
  dsimp only [idealPowerSubschemeIsoPullback, Iso.trans_hom, eqToIso.hom]
  rw [Category.assoc, Stacks.PuncturedSpectrumPicard.baseIdealSubschemeIsoPullback_hom_fst]
  exact Stacks.PuncturedSpectrumPicard.subscheme_eqToHom_comp_subschemeι _ _
    (baseIdealSheaf_pow A I q n).symm

private theorem comp_top_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    f.appTop (g.appTop t) = (f ≫ g).appTop t := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Every section at a sufficiently thick level agrees at level `n` with a global section. -/
theorem exists_appTop_pullback_map_eq_appTop_pullback_fst_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] (n : ℕ) :
    ∃ c : ℕ, ∀ t :
      Γ(pullback q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c))))), ⊤),
      ∃ a : Γ(P, ⊤),
        (pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
            q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
            (𝟙 P) (Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
            (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) (by
              rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                Ideal.Quotient.factor_comp_mk])).appTop t =
          (pullback.fst q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))).appTop a := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  have : SheafOfModules.IsCoherent (Scheme.unitModule P) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  obtain ⟨c, _, _, hr⟩ := exists_uniform_bound_cohomology_idealPowerQuotient_of_isProper
    A q I (Scheme.unitModule P) inferInstance 0
  refine ⟨c, fun t => ?_⟩
  let e := idealPowerSubschemeIsoPullback A q I
  let p := fun k : ℕ => pullback.fst q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ k))))
  let i := idealPowerSubschemeInclusion (baseIdealSheaf A I q) (Nat.le_add_right n c)
  let r := pullback.map q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))
            q (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + c)))))
            (𝟙 P) (Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_add_right n c)))))
            (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) (by
              rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                Ideal.Quotient.factor_comp_mk])
  obtain ⟨a, ha⟩ := lift_subscheme_section (baseIdealSheaf A I q) (Nat.le_add_right n c)
    (hr n (n + c) le_rfl) ((e (n + c)).hom.appTop t)
  refine ⟨a, ?_⟩
  have hf (k : ℕ) : (e k).hom ≫ p k = (baseIdealSheaf A I q ^ k).subschemeι :=
    comparison_fst A q I k
  have transition : (e n).hom ≫ r = i ≫ (e (n + c)).hom := by
    have : Mono (p (n + c)) := by
      rw [show p (n + c) = (e (n + c)).inv ≫
          (baseIdealSheaf A I q ^ (n + c)).subschemeι by
        rw [← hf, Iso.inv_hom_id_assoc]]
      infer_instance
    apply (cancel_mono (p (n + c))).mp
    have tr : r ≫ p (n + c) = p n := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    rw [Category.assoc, Category.assoc, tr, hf, hf]
    exact (Scheme.IdealSheafData.inclusion_subschemeι _).symm
  change r.appTop t = (p n).appTop a
  have : IsIso (e n).hom.appTop := by
    change IsIso (Scheme.Γ.map (e n).hom.op)
    infer_instance
  apply (ConcreteCategory.bijective_of_isIso (e n).hom.appTop).injective
  rw [comp_top_apply, comp_top_apply, transition, ← comp_top_apply, hf]
  exact ha

end AlgebraicGeometry
