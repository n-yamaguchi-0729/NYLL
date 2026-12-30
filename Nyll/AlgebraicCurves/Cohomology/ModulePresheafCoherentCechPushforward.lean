/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.OModulePresheafCechPushforward
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper

import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayCoherentRelHPresheafChow

/-! # Proper direct image of compatible families

On each affine of the target, restrict a family to the ordered cover of its
inverse image. Only injectivity of this map is needed over a noetherian ring.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.OModulePresheaf

section Restriction

variable {R B : Type u} [CommRing R] [CommRing B] {X : Scheme.{u}}
  {π : X ⟶ Spec (.of R)} (F : OModulePresheaf π)
  (U : X.Opens) (f : U.toScheme ⟶ Spec (.of B))

/-- Restriction to an open equipped with any new affine base. -/
def onOpenOver : OModulePresheaf f where
  obj V := F.obj (U.ι ''ᵁ V)
  addCommGroup V := F.addCommGroup _
  module V :=
    let _ : Module Γ(U.toScheme, V) (F.obj (U.ι ''ᵁ V)) := F.moduleSections _
    Module.compHom (F.obj (U.ι ''ᵁ V)) (f.sectionsRingMap V).hom
  moduleSections V := F.moduleSections _
  isScalarTower V := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom f V
    let : Module Γ(U.toScheme, V) (F.obj (U.ι ''ᵁ V)) := F.moduleSections _
    let : Module B (F.obj (U.ι ''ᵁ V)) :=
      Module.compHom (F.obj (U.ι ''ᵁ V)) (f.sectionsRingMap V).hom
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  res {V W} h :=
    let : Module Γ(U.toScheme, W) (F.obj (U.ι ''ᵁ W)) := F.moduleSections _
    let : Module Γ(U.toScheme, V) (F.obj (U.ι ''ᵁ V)) := F.moduleSections _
    let : Module B (F.obj (U.ι ''ᵁ W)) :=
      Module.compHom (F.obj (U.ι ''ᵁ W)) (f.sectionsRingMap W).hom
    let : Module B (F.obj (U.ι ''ᵁ V)) :=
      Module.compHom (F.obj (U.ι ''ᵁ V)) (f.sectionsRingMap V).hom
    { toFun := F.res (U.ι.image_mono h)
      map_add' := map_add _
      map_smul' := fun a x => by
        let _ : Module Γ(U.toScheme, W) (F.obj (U.ι ''ᵁ W)) := F.moduleSections _
        let _ : Module Γ(U.toScheme, V) (F.obj (U.ι ''ᵁ V)) := F.moduleSections _
        change F.res (U.ι.image_mono h) ((f.sectionsRingMap W).hom a • x) =
          (f.sectionsRingMap V).hom a • F.res (U.ι.image_mono h) x
        erw [F.res_smul]
        exact congrArg (fun b : Γ(U.toScheme, V) => b • F.res (U.ι.image_mono h) x)
          (f.sectionsRingMap_map_apply (homOfLE h).op a) }
  res_smul _ a x := F.res_smul _ a x
  res_refl V := by
    let : Module Γ(U.toScheme, V) (F.obj (U.ι ''ᵁ V)) := F.moduleSections _
    let : Module B (F.obj (U.ι ''ᵁ V)) :=
      Module.compHom (F.obj (U.ι ''ᵁ V)) (f.sectionsRingMap V).hom
    exact LinearMap.ext fun x => F.res_refl_apply _ x
  res_comp {V _ W} _ _ := by
    let : Module Γ(U.toScheme, W) (F.obj (U.ι ''ᵁ W)) := F.moduleSections _
    let : Module Γ(U.toScheme, V) (F.obj (U.ι ''ᵁ V)) := F.moduleSections _
    let : Module B (F.obj (U.ι ''ᵁ W)) :=
      Module.compHom (F.obj (U.ι ''ᵁ W)) (f.sectionsRingMap W).hom
    let : Module B (F.obj (U.ι ''ᵁ V)) :=
      Module.compHom (F.obj (U.ι ''ᵁ V)) (f.sectionsRingMap V).hom
    exact LinearMap.ext fun x => (F.res_res _ _ x).symm

private theorem clearAt (h : F.IsQuasicoherent) (W : X.affineOpens) (a : Γ(X, W.val))
    (T : X.Opens) (i : T ≤ W.val) (eq : T = X.basicOpen a) :
    (∀ x : F.obj T, ∃ (n : ℕ) (y : F.obj W.val),
      F.res i y = (X.presheaf.map (homOfLE i).op).hom (a ^ n) • x) ∧
    (∀ y : F.obj W.val, F.res i y = 0 → ∃ n : ℕ, (a ^ n : Γ(X, W.val)) • y = 0) := by
  subst T
  exact h W a

theorem IsQuasicoherent.onOpenOver (h : F.IsQuasicoherent) :
    (F.onOpenOver U f).IsQuasicoherent := by
  intro V a
  let W : X.affineOpens := ⟨U.ι ''ᵁ V.val, V.property.image_of_isOpenImmersion _⟩
  apply clearAt F h W (show Γ(X, W.val) from a) (U.ι ''ᵁ U.toScheme.basicOpen a)
    (U.ι.image_mono (U.toScheme.basicOpen_le a))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Scheme.Opens.mem_basicOpen_toScheme.mp hy
  · intro hx
    have le : X.basicOpen (show Γ(X, W.val) from a) ≤ U :=
      (X.basicOpen_le _).trans (Scheme.Opens.ι_image_le _ _)
    exact ⟨⟨x, le hx⟩, Scheme.Opens.mem_basicOpen_toScheme.mpr hx, rfl⟩

end Restriction

namespace cechPushforward

variable {A : Type u} [CommRing A] {P X : Scheme.{u}} (p : X ⟶ P)
  (q : P ⟶ Spec (.of A)) [IsSeparated q] (K : X.OrderedAffineCover)
  (F : OModulePresheaf (p ≫ q)) {W : P.Opens} (hw : IsAffineOpen W)

private def overCover : (p ⁻¹ᵁ W).toScheme.OrderedAffineCover where
  ι := K.ι
  U i := (p ⁻¹ᵁ W).ι ⁻¹ᵁ K.U i
  isAffineOpen i := by
    rw [← (p ⁻¹ᵁ W).ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    exact Scheme.OrderedAffineCover.fiberAffineOpen p q (K.isAffineOpen i) hw
  iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top _ K.iSup_eq_top

private abbrev localSections :=
  F.onOpenOver (p ⁻¹ᵁ W) ((p ∣_ W) ≫ hw.isoSpec.hom)

local notation "L" => overCover p q K hw


private theorem chartEq (s : (L).Idx 0) :
    (p ⁻¹ᵁ W).ι ''ᵁ (L).inter s = chart p K W (s.val 0) := by
  have same : (L).inter s = (L).U (s.val 0) := le_antisymm ((L).inter_le s 0)
    (le_iInf fun i => by rw [Fin.eq_zero i])
  rw [same]
  change (p ⁻¹ᵁ W).ι ''ᵁ ((p ⁻¹ᵁ W).ι ⁻¹ᵁ K.U (s.val 0)) = K.U (s.val 0) ⊓ p ⁻¹ᵁ W
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

private def evaluate (s : (L).Idx 0) :
    (cechPushforward p q K F).obj W →ₗ[Γ(P, W)] (localSections p q F hw).obj ((L).inter s) where
  toFun x := F.res (chartEq p q K hw s).le (x.val (s.val 0))
  map_add' x y := map_add (F.res (chartEq p q K hw s).le) (x.val (s.val 0)) (y.val (s.val 0))
  map_smul' a x := by
    let O := (L).inter s
    let : Module Γ((p ⁻¹ᵁ W).toScheme, O) (F.obj ((p ⁻¹ᵁ W).ι ''ᵁ O)) := F.moduleSections _
    change F.res (chartEq p q K hw s).le
        ((toChart p K W (s.val 0)).hom a • x.val (s.val 0)) =
      (((p ∣_ W) ≫ hw.isoSpec.hom).sectionsRingMap O).hom a •
        F.res (chartEq p q K hw s).le (x.val (s.val 0))
    erw [F.res_smul, Leray.restrict_scalars, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    rfl

private theorem closed (x : (cechPushforward p q K F).obj W) :
    (LinearMap.pi (evaluate p q K F hw)) x ∈ (localSections p q F hw).H0 L := by
  apply LinearMap.mem_ker.mpr
  funext s
  rw [d_apply]
  erw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Pi.zero_apply]
  erw [one_zsmul, neg_one_zsmul, add_neg_eq_zero]
  let i := fun j : Fin 2 => ((L).face s j).val 0
  let h := fun j : Fin 2 => (p ⁻¹ᵁ W).ι.image_mono (CechCochains.inter_le_omit (L).U s.val j)
  let k := fun j : Fin 2 => (chartEq p q K hw ((L).face s j)).le
  have agree := (mem_cocycles_iff p q K F W _).mp x.property (i 0) (i 1)
  have z := congrArg (F.res (le_inf ((h 0).trans (k 0)) ((h 1).trans (k 1)))) agree
  change F.res (h 0) (F.res (k 0) (x.val (i 0))) = F.res (h 1) (F.res (k 1) (x.val (i 1)))
  erw [F.res_res, F.res_res] at z ⊢
  exact z

include hw in
theorem finiteOnAffine [IsProper p] [IsNoetherianRing Γ(P, W)]
    (hc : F.IsCoherent) (hqc : F.IsQuasicoherent) :
    Module.Finite Γ(P, W) ((cechPushforward p q K F).obj W) := by
  have coh : (localSections p q F hw).IsCoherent := fun V =>
    hc ⟨(p ⁻¹ᵁ W).ι ''ᵁ V.val, V.property.image_of_isOpenImmersion _⟩
  have qc : (localSections p q F hw).IsQuasicoherent := IsQuasicoherent.onOpenOver F _ _ hqc
  have finite := (cechFinite_of_isProper (localSections p q F hw) coh qc L).1
  let e := (LinearMap.pi (evaluate p q K F hw)).codRestrict
    ((localSections p q F hw).H0 L) (closed p q K F hw)
  refine Module.Finite.of_injective e ?_
  intro x y he
  apply cechPushforward.ext
  intro i
  let s : (L).Idx 0 := ⟨fun _ => i, by intro a b h; omega⟩
  have eq := congrFun (congrArg Subtype.val he) s
  have back := congrArg (F.res (chartEq p q K hw s).ge) eq
  change F.res (chartEq p q K hw s).ge (F.res (chartEq p q K hw s).le (x.val i)) =
    F.res (chartEq p q K hw s).ge (F.res (chartEq p q K hw s).le (y.val i)) at back
  rwa [F.res_res, F.res_res, F.res_refl_apply, F.res_refl_apply] at back

end cechPushforward

theorem isCoherent_cechPushforward_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsSeparated q] [LocallyOfFiniteType q]
    {V' : Scheme.{u}} (p : V' ⟶ P) [IsProper p]
    (K' : V'.OrderedAffineCover) (G : OModulePresheaf (p ≫ q)) (hc : G.IsCoherent) (hqc :
      G.IsQuasicoherent) :
    (OModulePresheaf.cechPushforward p q K' G).IsCoherent := by
  intro W
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsNoetherianRing Γ(P, W.val) := IsLocallyNoetherian.component_noetherian W
  exact cechPushforward.finiteOnAffine p q K' G W.property hc hqc

end AlgebraicGeometry.OModulePresheaf
