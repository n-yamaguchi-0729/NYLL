/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.OrderedAffineCoverCechOrdered
public import Mathlib.GroupTheory.Perm.Sign
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap

/-! # Pullback along a refinement via the full Čech complex -/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Scheme.OrderedAffineCover

variable {X Y : Scheme.{u}} (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover)
  (lam : 𝒲.ι → 𝒦.ι)

/-- Sort the injective image of a simplex under the refinement. -/
def sortIdx {n : ℕ} (s : 𝒲.Idx n) (hinj : Function.Injective (lam ∘ s.val)) : 𝒦.Idx n :=
  ⟨(lam ∘ s.val) ∘ Tuple.sort (lam ∘ s.val), CechCochains.strictMono_sort _ hinj⟩

theorem sortIdx_val {n : ℕ} (s : 𝒲.Idx n) (hinj : Function.Injective (lam ∘ s.val)) :
    (𝒲.sortIdx 𝒦 lam s hinj).val = (lam ∘ s.val) ∘ Tuple.sort (lam ∘ s.val) :=
  rfl

theorem inter_le_preimage_inter_sortIdx (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    {n : ℕ} (s : 𝒲.Idx n) (hinj : Function.Injective (lam ∘ s.val)) :
    𝒲.inter s ≤ h ⁻¹ᵁ 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj) := by
  exact (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam s.val).trans
    (h.preimage_mono (CechCochains.inter_comp_perm (X := TopCat.of Y) 𝒦.U
      (lam ∘ s.val) (Tuple.sort (lam ∘ s.val))).ge)

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable {X Y : Scheme.{u}} {πX : X ⟶ Spec (.of R')} {πY : Y ⟶ Spec (.of R)}

/-- Restrict a section along an inclusion into a preimage open. -/
def along (πX : X ⟶ Spec (.of R')) (πY : Y ⟶ Spec (.of R)) (h : X ⟶ Y)
    {W : X.Opens} {T : Y.Opens} (e : W ≤ h ⁻¹ᵁ T) :
    (unit πY).obj T →+ (unit πX).obj W :=
  (h.appLE T W e).hom.toAddMonoidHom

theorem along_res (h : X ⟶ Y) {W : X.Opens} {T T' : Y.Opens}
    (e : W ≤ h ⁻¹ᵁ T) (i : T ≤ T') (e' : W ≤ h ⁻¹ᵁ T') (x : (unit πY).obj T') :
    along πX πY h e ((unit πY).res i x) = along πX πY h e' x := by
  change (Y.presheaf.map (homOfLE i).op ≫ h.appLE T W e).hom x = _
  rw [Scheme.Hom.map_appLE]
  rfl

theorem res_along (h : X ⟶ Y) {W W' : X.Opens} {T T' : Y.Opens}
    (e : W ≤ h ⁻¹ᵁ T) (e' : W' ≤ h ⁻¹ᵁ T') (i : W ≤ W') (j : T ≤ T')
    (x : (unit πY).obj T') :
    (unit πX).res i (along πX πY h e' x) = along πX πY h e ((unit πY).res j x) := by
  rw [along_res h e j (i.trans e')]
  change (h.appLE T' W' e' ≫ X.presheaf.map (homOfLE i).op).hom x = _
  rw [Scheme.Hom.appLE_map]
  rfl

theorem ounitPullback_along (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (z : (unit πY).ocochain 𝒦 n) (t : 𝒲.OIdx n) :
    ounitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z t =
      along πX πY h (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t) (z (lam ∘ t)) := rfl

/-- Extend alternatingly before pulling back. No ordering condition on the refinement is needed. -/
def unitPullback (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (z : (unit πY).cochain 𝒦 n) : (unit πX).cochain 𝒲 n :=
  (unit πX).ores 𝒲 n (ounitPullback (πX := πX) h 𝒲 𝒦 lam hlam n ((unit πY).oext 𝒦 n z))

theorem unitPullback_apply_of_injective (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 :
  Y.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (z : (unit πY).cochain 𝒦 n) (s : 𝒲.Idx n) (hinj : Function.Injective (lam ∘ s.val)) :
    unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z s =
      ((Equiv.Perm.sign (Tuple.sort (lam ∘ s.val)) : ℤˣ) : ℤ) •
        (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)).op).hom
          ((h.app (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj))).hom (z (𝒲.sortIdx 𝒦 lam s hinj))) := by
  let t := lam ∘ s.val
  have eval : (unit πY).oext 𝒦 n z (lam ∘ s.val) =
      ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
        (unit πY).res (CechCochains.inter_comp_perm (X := TopCat.of Y) 𝒦.U t (Tuple.sort t)).ge
          (z (𝒲.sortIdx 𝒦 lam s hinj)) :=
    CechCochains.c_apply_injective 𝒦.U (unit πY).cechAb z t hinj
  erw [unitPullback, ores_apply, ounitPullback_along, eval, map_zsmul,
    along_res h _ _ (𝒲.inter_le_preimage_inter_sortIdx h 𝒦 lam hlam s hinj)]
  rfl

theorem unitPullback_apply_of_not_injective (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 :
  Y.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (z : (unit πY).cochain 𝒦 n) (s : 𝒲.Idx n) (hinj : ¬ Function.Injective (lam ∘ s.val)) :
    unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z s = 0 := by
  have vanish : (unit πY).oext 𝒦 n z (lam ∘ s.val) = 0 :=
    CechCochains.c_apply_not_injective 𝒦.U (unit πY).cechAb z _ hinj
  erw [unitPullback, ores_apply, ounitPullback_along, vanish, map_zero]
  rfl

theorem ores_ounitPullback_oext
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    (OModulePresheaf.unit πX).ores 𝒲 n
        (OModulePresheaf.ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam n
          ((OModulePresheaf.unit πY).oext 𝒦 n z)) =
      OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := rfl

theorem od_ounitPullback
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (c : (OModulePresheaf.unit πY).ocochain 𝒦 n) :
    Stacks.CechKunneth.d (OModulePresheaf.unit πX).cechBasePresheaf 𝒲.U n
      (OModulePresheaf.ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam n c) =
      OModulePresheaf.ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam (n + 1)
        (Stacks.CechKunneth.d (OModulePresheaf.unit πY).cechBasePresheaf 𝒦.U n c) := by
  funext t
  erw [od_apply, ounitPullback_along, od_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [ounitPullback_along, map_zsmul]
  exact congrArg (fun x : (unit πX).obj (Stacks.CechKunneth.inter 𝒲.U t) => ((-1 : ℤ) ^ j.val) • x)
    (res_along (πX := πX) (πY := πY) h
      (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t)
      (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam (𝒲.oface t j))
      (Stacks.CechKunneth.inter_le_comp 𝒲.U j.succAbove t)
      (Stacks.CechKunneth.inter_le_comp 𝒦.U j.succAbove (lam ∘ t))
      (c (𝒦.oface (lam ∘ t) j)))

private theorem along_product (h : X ⟶ Y) {W : X.Opens} {T : Y.Opens}
    (e : W ≤ h ⁻¹ᵁ T) (x y : (unit πY).obj T) :
    along πX πY h e ((show Γ(Y, T) from x) • y) =
      (show Γ(X, W) from along πX πY h e x) • along πX πY h e y :=
  map_mul (h.appLE T W e).hom (show Γ(Y, T) from x) (show Γ(Y, T) from y)

theorem ounitPullback_ocup
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (a b n : ℕ) (hn : a + b = n)
    (α : (OModulePresheaf.unit πY).ocochain 𝒦 a) (β : (OModulePresheaf.unit πY).ocochain 𝒦 b) :
    OModulePresheaf.ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam n
        ((OModulePresheaf.unit πY).ocup 𝒦 a b n hn α β) =
      (OModulePresheaf.unit πX).ocup 𝒲 a b n hn
        (OModulePresheaf.ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam a α)
        (OModulePresheaf.ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam b β) := by
  funext t
  rw [ounitPullback_along, ocup_apply, ocup_apply, ounitPullback_along, ounitPullback_along]
  let u := 𝒲.ofrontFace a b n hn t
  let v := 𝒲.obackFace a b n hn t
  have left := res_along (πX := πX) (πY := πY) h
    (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t)
    (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam u)
    (Stacks.CechKunneth.inter_le_comp 𝒲.U (Scheme.OrderedAffineCover.prefixVertices hn) t)
    (Stacks.CechKunneth.inter_le_comp 𝒦.U (Scheme.OrderedAffineCover.prefixVertices hn) (lam ∘ t))
      (α (lam ∘ u))
  have right := res_along (πX := πX) (πY := πY) h
    (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t)
    (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam v)
    (Stacks.CechKunneth.inter_le_comp 𝒲.U (Scheme.OrderedAffineCover.suffixVertices hn) t)
    (Stacks.CechKunneth.inter_le_comp 𝒦.U (Scheme.OrderedAffineCover.suffixVertices hn) (lam ∘ t))
      (β (lam ∘ v))
  exact (along_product (πX := πX) (πY := πY) h
    (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t)
    ((unit πY).res (Stacks.CechKunneth.inter_le_comp 𝒦.U
      (Scheme.OrderedAffineCover.prefixVertices hn) (lam ∘ t)) (α (lam ∘ u)))
    ((unit πY).res (Stacks.CechKunneth.inter_le_comp 𝒦.U
      (Scheme.OrderedAffineCover.suffixVertices hn) (lam ∘ t)) (β (lam ∘ v)))).trans
    (congrArg₂ (fun x y : (unit πX).obj (Stacks.CechKunneth.inter 𝒲.U t) =>
      (show Γ(X, Stacks.CechKunneth.inter 𝒲.U t) from x) • y) left.symm right.symm)

end OModulePresheaf

end AlgebraicGeometry
