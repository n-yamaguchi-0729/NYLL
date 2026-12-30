/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayHTotEquiv
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayHomRelHPresheafZero
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-! # Descent of primitives along a split morphism

Fix a primitive on the section. On each chart, subtract the unique
section needed to obtain that primitive after pullback. Such normalized
solutions agree on affine intersections by degree-zero exactness.
-/

public section
open CategoryTheory
universe u
open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.OModulePresheaf
open Leray

namespace SectionDescent
noncomputable section
variable {R : Type u} [CommRing R] {X P : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) (p : P ⟶ X) (W : P.OrderedAffineCover)

private def localize (U : X.Opens) {n : ℕ} (x : (unit (p ≫ π)).cochain W n) :
    relAltC p π W U n :=
  fun t => (unit (p ≫ π)).res (inf_le_left : W.inter t ⊓ p ⁻¹ᵁ U ≤ W.inter t) (x t)

private theorem localize_d (U : X.Opens) (x : (unit (p ≫ π)).cochain W 0) :
    relAltd p π W U 0 (localize π p W U x) = localize π p W U ((unit (p ≫ π)).d W 0 x) := by
  let F := unit (p ≫ π)
  refine (natural_d F (pushOpen p π U) W
    (fun A => F.res (inf_le_left : A ⊓ p ⁻¹ᵁ U ≤ A)) ?_ 0 x).symm
  intro A B h y
  exact (F.res_res (inf_le_left : A ⊓ p ⁻¹ᵁ U ≤ A) h y).trans
    (F.res_res (inf_le_inf_right (p ⁻¹ᵁ U) h) inf_le_left y).symm

private def constant (U : X.Opens) (x : Γ(P, p ⁻¹ᵁ U)) : relAltC p π W U 0 :=
  fun t => (unit (p ≫ π)).res (inf_le_right : W.inter t ⊓ p ⁻¹ᵁ U ≤ p ⁻¹ᵁ U) x

private theorem resComp {U V W : P.Opens} (h : U ≤ V) (k : V ≤ W) (x : Γ(P, W)) :
    (P.presheaf.map (homOfLE h).op).hom ((P.presheaf.map (homOfLE k).op).hom x) =
      (P.presheaf.map (homOfLE (h.trans k)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

private theorem appComp {U V : P.Opens} {W T : X.Opens} (s : X ⟶ P)
    (h : T ≤ W) (k : W ≤ s ⁻¹ᵁ U) (i : V ≤ U) (l : T ≤ s ⁻¹ᵁ V) (x : Γ(P, U)) :
    (X.presheaf.map (homOfLE h).op).hom ((s.appLE U W k).hom x) =
      (s.appLE V T l).hom ((P.presheaf.map (homOfLE i).op).hom x) := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom (s.map_appLE l (homOfLE i).op).symm x

private theorem appId {s : X ⟶ X} (hs : s = 𝟙 X) {U W : X.Opens} (e : W ≤ s ⁻¹ᵁ U)
    (h : W ≤ U) (x : Γ(X, U)) :
    (s.appLE U W e).hom x = (X.presheaf.map (homOfLE h).op).hom x := by
  subst s
  erw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
  rfl

private theorem constant_closed (U : X.Opens) (x : Γ(P, p ⁻¹ᵁ U)) :
    relAltd p π W U 0 (constant π p W U x) = 0 := by
  funext t
  rw [relAltd_apply', Fin.sum_univ_two]
  change _ = (0 : Γ(P, W.inter t ⊓ p ⁻¹ᵁ U))
  simp only [constant, unit_res_apply, Fin.val_one,
    Fin.val_zero, pow_one, pow_zero, one_zsmul, neg_one_zsmul]
  erw [resComp, resComp]
  exact add_neg_cancel _

private theorem integrate (U : X.Opens) (z : relAltC p π W U 0) (hz : relAltd p π W U 0 z = 0) :
    ∃ x : Γ(P, p ⁻¹ᵁ U), constant π p W U x = z := by
  let q := Submodule.quotEquivOfEqBot (relAltHB p π W U 0) rfl
  let e := (sectionClass p π W U).trans q
  obtain ⟨y, hy⟩ := e.surjective ⟨z, hz⟩
  let F := unit (p ≫ π)
  let h : p ⁻¹ᵁ U ≤ ⊤ ⊓ p ⁻¹ᵁ U := le_inf le_top le_rfl
  refine ⟨F.res h y, ?_⟩
  have value : relAug p π W U y = z := congrArg Subtype.val hy
  funext t
  refine Eq.trans ?_ (congrFun value t)
  exact F.res_res (inf_le_right : W.inter t ⊓ p ⁻¹ᵁ U ≤ p ⁻¹ᵁ U) h y

private theorem constant_injective (U : X.Opens) : Function.Injective (constant π p W U) := by
  intro x y eq
  let F := unit (p ≫ π)
  let h : ⊤ ⊓ p ⁻¹ᵁ U ≤ p ⁻¹ᵁ U := inf_le_right
  have comp (a : Γ(P, p ⁻¹ᵁ U)) : relAug p π W U (F.res h a) = constant π p W U a :=
    funext fun t => F.res_res (inf_le_inf_right (p ⁻¹ᵁ U) (le_top : W.inter t ≤ ⊤)) h a
  have base : F.res h x = F.res h y := by
    apply (sectionClass p π W U).injective
    apply (Submodule.quotEquivOfEqBot (relAltHB p π W U 0) rfl).injective
    exact Subtype.ext ((comp x).trans (eq.trans (comp y).symm))
  let r : p ⁻¹ᵁ U ≤ ⊤ ⊓ p ⁻¹ᵁ U := le_inf le_top le_rfl
  have same := congrArg (F.res r) base
  erw [F.res_res, F.res_res, F.res_refl_apply, F.res_refl_apply] at same
  exact same

variable (s : X ⟶ P) [IsAffineHom s] (hs : s ≫ p = 𝟙 X)
local notation "K" => W.preimage s

include hs in
private theorem inside {n : ℕ} (t : W.Idx n) (U : X.Opens) :
    (K).inter t ⊓ U ≤ s ⁻¹ᵁ (W.inter t ⊓ p ⁻¹ᵁ U) := by
  have rev : U ≤ s ⁻¹ᵁ (p ⁻¹ᵁ U) := by rw [← Scheme.Hom.comp_preimage, hs]; exact le_rfl
  exact inf_le_inf (W.preimage_inter s t).le rev

private def evaluate (hs : s ≫ p = 𝟙 X) (U : X.Opens) {n : ℕ} (z : relAltC p π W U n) :
    relAltC (𝟙 X) π (K) U n :=
  fun t => (s.appLE _ _ (inside p W s hs t U)).hom (z t)

include hs

private theorem evaluate_d (U : X.Opens) (z : relAltC p π W U 0) :
    relAltd (𝟙 X) π (K) U 0 (evaluate π p W s hs U z) =
      evaluate π p W s hs U (relAltd p π W U 0 z) := by
  funext t
  rw [relAltd_apply']
  unfold evaluate
  erw [relAltd_apply', map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul]
  exact congrArg (_ • ·) (appComp s _ _ _ _ _)

private theorem evaluate_constant (U : X.Opens) (x : Γ(X, U)) :
    evaluate π p W s hs U (constant π p W U ((p.app U).hom x)) =
      constant π (𝟙 X) (K) U x := by
  funext t
  change (s.appLE _ _ (inside p W s hs t U)).hom
    ((p.appLE U _ inf_le_right).hom x) = (X.presheaf.map (homOfLE inf_le_right).op).hom x
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact appId hs _ _ x

private theorem unique (U : X.Opens) (onto : Function.Surjective (p.app U).hom)
    (x y : relAltC p π W U 0) (deriv : relAltd p π W U 0 x = relAltd p π W U 0 y)
    (base : evaluate π p W s hs U x = evaluate π p W s hs U y) : x = y := by
  obtain ⟨a, ha⟩ := integrate π p W U (x - y) (by rw [map_sub, deriv, sub_self])
  obtain ⟨b, rfl⟩ := onto a
  have vanish : constant π (𝟙 X) (K) U b = constant π (𝟙 X) (K) U 0 := by
    rw [← evaluate_constant π p W s hs, ha]
    funext t
    change (s.appLE _ _ (inside p W s hs t U)).hom (x t - y t) = _
    erw [map_sub]
    exact (sub_eq_zero.mpr (congrFun base t)).trans (map_zero _).symm
  have hb : b = 0 := constant_injective π (𝟙 X) (K) U vanish
  apply sub_eq_zero.mp
  rw [← ha, hb, map_zero]
  exact funext fun _ => map_zero _

end
end SectionDescent
open SectionDescent

theorem exists_d_eq_of_d_comap_section_eq_of_forall_preimage_chart
    {R : Type u} [CommRing R] {X P : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R)) [IsSeparated πX]
    (p : P ⟶ X) [IsSeparated (p ≫ πX)]
    (s : X ⟶ P) [IsAffineHom s] (hs : s ≫ p = 𝟙 X)
    (hp : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (p.app U).hom)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p ≫ πX)).cochain 𝒲 1)
    (_hc : (OModulePresheaf.unit (p ≫ πX)).d 𝒲 1 c = 0)
    (hcU : ∀ i : 𝒲.ι, ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p ⁻¹ᵁ (s ⁻¹ᵁ 𝒲.U i)),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left :
            𝒲.inter t ⊓ p ⁻¹ᵁ (s ⁻¹ᵁ 𝒲.U i) ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p ⁻¹ᵁ (s ⁻¹ᵁ 𝒲.U i))
                (CechCochains.inter_le_omit 𝒲.U t.val j))).op).hom (β (𝒲.face t j)))
    (hcs : ∃ b : (OModulePresheaf.unit πX).cochain (𝒲.preimage s) 0,
      (OModulePresheaf.unit πX).d (𝒲.preimage s) 0 b = fun t =>
        (X.presheaf.map (homOfLE ((𝒲.preimage_inter s t).le)).op).hom
          ((s.app (𝒲.inter t)).hom (c t))) :
    ∃ b : (OModulePresheaf.unit (p ≫ πX)).cochain 𝒲 0, (OModulePresheaf.unit (p ≫ πX)).d 𝒲 0 b = c
      := by
  classical
  obtain ⟨b, db⟩ := hcs
  let K := 𝒲.preimage s
  let F := unit πX
  let A := unit (p ≫ πX)
  let target (U : X.Opens) : relAltC (𝟙 X) πX K U 0 :=
    fun t => F.res (inf_le_left : K.inter t ⊓ U ≤ K.inter t) (b t)
  have normalize (i : 𝒲.ι) :
      ∃ x : relAltC p πX 𝒲 (K.U i) 0,
        relAltd p πX 𝒲 (K.U i) 0 x = localize πX p 𝒲 (K.U i) c ∧
        evaluate πX p 𝒲 s hs (K.U i) x = target (K.U i) := by
    let U := K.U i
    obtain ⟨z, hz⟩ := hcU i
    have dz : relAltd p πX 𝒲 U 0 z = localize πX p 𝒲 U c := funext fun t => (hz t).symm
    have closed : relAltd (𝟙 X) πX K U 0 (evaluate πX p 𝒲 s hs U z - target U) = 0 := by
      erw [map_sub, evaluate_d, dz, sub_eq_zero]
      change _ = relAltd (𝟙 X) πX K U 0 (localize πX (𝟙 X) K U b)
      erw [localize_d]
      funext t
      have value : F.d K 0 b t = (s.appLE _ _ (𝒲.preimage_inter s t).le).hom (c t) := congrFun db t
      change (s.appLE _ _ (inside p 𝒲 s hs t U)).hom
        ((P.presheaf.map (homOfLE inf_le_left).op).hom (c t)) =
        (X.presheaf.map (homOfLE inf_le_left).op).hom (F.d K 0 b t)
      rw [value]
      exact (appComp s _ _ _ _ _).symm
    obtain ⟨a, ha⟩ := integrate πX (𝟙 X) K U _ closed
    refine ⟨(show relAltC p πX 𝒲 U 0 from z) - constant πX p 𝒲 U ((p.app U).hom a), ?_, ?_⟩
    · rw [map_sub, constant_closed, sub_zero, dz]
    · have eq := (evaluate_constant πX p 𝒲 s hs U a).trans ha
      funext t
      exact (map_sub (s.appLE _ _ (inside p 𝒲 s hs t U)).hom _ _).trans
        ((congrArg (fun y => evaluate πX p 𝒲 s hs U z t - y) (congrFun eq t)).trans
          (sub_sub_cancel _ _))
  choose x deriv matchBase using normalize
  have restrict {U : X.Opens} (i : K.ι) (h : U ≤ K.U i) :
      relAltd p πX 𝒲 U 0 (relRes p πX 𝒲 h 0 (x i)) = localize πX p 𝒲 U c ∧
      evaluate πX p 𝒲 s hs U (relRes p πX 𝒲 h 0 (x i)) = target U := by
    constructor
    · erw [← LinearMap.comp_apply, ← relRes_comm, LinearMap.comp_apply, deriv]
      exact funext fun t => A.res_res (inf_le_inf_left (𝒲.inter t) (p.preimage_mono h))
        inf_le_left (c t)
    · funext t
      let sub := inf_le_inf_left (K.inter t) h
      refine Eq.trans ?_ ((congrArg (F.res sub) (congrFun (matchBase i) t)).trans
        (F.res_res sub inf_le_left (b t)))
      change (s.appLE _ _ (inside p 𝒲 s hs t U)).hom
        ((P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t) (p.preimage_mono h))).op).hom
          (x i t)) = (X.presheaf.map (homOfLE sub).op).hom
            ((s.appLE _ _ (inside p 𝒲 s hs t (K.U i))).hom (x i t))
      exact (appComp s _ _ _ _ _).symm
  let column (a : K.Idx 0) := relRes p πX 𝒲 (K.inter_le a 0) 0 (x (a.val 0))
  let z : biC p πX K 𝒲 0 0 := fun t => column t.1 t.2
  have vertical : dV p πX K 𝒲 0 0 z = biAug p πX K 𝒲 1 c :=
    funext fun t => congrFun (restrict _ (K.inter_le t.1 0)).1 t.2
  have horizontal : dH p πX K 𝒲 0 0 z = 0 := by
    funext t
    let face (j : Fin 2) := K.face t.1 j
    let inc (j : Fin 2) := CechCochains.inter_le_omit K.U t.1.val j
    let sub (j : Fin 2) := (inc j).trans (K.inter_le (face j) 0)
    let y (j : Fin 2) := relRes p πX 𝒲 (sub j) 0 (x ((face j).val 0))
    have spec (j : Fin 2) := restrict _ (sub j)
    have same : y 0 = y 1 := SectionDescent.unique πX p 𝒲 s hs _
      (hp _ (Stacks.Cech.inter_isAffineOpen πX K.U K.isAffineOpen t.1.val)) _ _
      ((spec 0).1.trans (spec 1).1.symm) ((spec 0).2.trans (spec 1).2.symm)
    have val (j : Fin 2) : (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t.2)
        (p.preimage_mono (inc j)))).op).hom (z (face j, t.2)) = y j t.2 :=
      A.res_res (inf_le_inf_left _ (p.preimage_mono (inc j)))
        (inf_le_inf_left _ (p.preimage_mono (K.inter_le (face j) 0))) _
    rw [dH_apply', Fin.sum_univ_two]
    erw [val 0, val 1, same]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Pi.zero_apply]
    erw [one_zsmul, neg_one_zsmul, add_neg_cancel]
    rfl
  obtain ⟨_, exactRow, injective⟩ := rows_exact p πX K 𝒲
  have mem : z ∈ LinearMap.range (biAug p πX K 𝒲 0) := by
    rw [← exactRow]
    exact horizontal
  obtain ⟨a, ha⟩ := mem
  rw [← ha] at vertical
  exact ⟨a, injective 1 ((LinearMap.congr_fun (dV_comp_biAug p πX K 𝒲 0) a).symm.trans vertical)⟩

end AlgebraicGeometry.OModulePresheaf
