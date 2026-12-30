/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.OrderedAffineCoverCechCup
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap

/-! # Full tuples and the ordered comparison of Stacks 01FJ -/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Scheme.OrderedAffineCover

variable {V : Scheme.{u}} (K : V.OrderedAffineCover)

/-- Index tuples with repetitions allowed. -/
abbrev OIdx (n : ℕ) := Fin (n + 1) → K.ι

/-- Delete one entry of an index tuple. -/
def oface {n : ℕ} (t : K.OIdx (n + 1)) (j : Fin (n + 2)) : K.OIdx n :=
  t ∘ j.succAbove

theorem oface_apply {n : ℕ} (t : K.OIdx (n + 1)) (j : Fin (n + 2)) (k : Fin (n + 1)) :
    K.oface t j k = t (j.succAbove k) := rfl

/-- The initial block of the tuple. -/
def ofrontFace (a b n : ℕ) (h : a + b = n) (t : K.OIdx n) : K.OIdx a :=
  t ∘ prefixVertices h

/-- The final block of the tuple. -/
def obackFace (a b n : ℕ) (h : a + b = n) (t : K.OIdx n) : K.OIdx b :=
  t ∘ suffixVertices h

theorem ointer_le_preimage_ointer_comp {X Y : Scheme.{u}} (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover)
    (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    {n : ℕ} (t : 𝒲.OIdx n) : Stacks.CechKunneth.inter 𝒲.U t ≤
      h ⁻¹ᵁ Stacks.CechKunneth.inter 𝒦.U (lam ∘ t) := by
  unfold Stacks.CechKunneth.inter
  rw [Stacks.Cech.preimage_iInf]
  exact iInf_mono fun j => hlam (t j)

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

/-- Čech cochains indexed by arbitrary tuples. -/
abbrev ocochain (n : ℕ) := ∀ t : K.OIdx n, F.obj (Stacks.CechKunneth.inter K.U t)

theorem od_apply (n : ℕ) (c : F.ocochain K n) (t : K.OIdx (n + 1)) :
    Stacks.CechKunneth.d F.cechBasePresheaf K.U n c t =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        F.res (Stacks.CechKunneth.inter_le_comp K.U j.succAbove t) (c (K.oface t j)) := rfl

/-- Cup product on cochains indexed by arbitrary tuples. -/
def ocup (a b n : ℕ) (h : a + b = n) (α : (unit π).ocochain K a) (β : F.ocochain K b) :
    F.ocochain K n := fun t =>
  F.cupSection
    (Stacks.CechKunneth.inter_le_comp K.U (Scheme.OrderedAffineCover.prefixVertices h) t)
    (Stacks.CechKunneth.inter_le_comp K.U (Scheme.OrderedAffineCover.suffixVertices h) t)
    (α (K.ofrontFace a b n h t)) (β (K.obackFace a b n h t))

theorem ocup_apply (a b n : ℕ) (h : a + b = n) (α : (unit π).ocochain K a) (β : F.ocochain K b)
  (t : K.OIdx n) :
    F.ocup K a b n h α β t =
      (V.presheaf.map (homOfLE (Stacks.CechKunneth.inter_le_comp K.U
        (Scheme.OrderedAffineCover.prefixVertices h) t)).op).hom (α
        (K.ofrontFace a b n h t))
        • F.res (Stacks.CechKunneth.inter_le_comp K.U
          (Scheme.OrderedAffineCover.suffixVertices h) t) (β (K.obackFace a b n h t)) :=
  rfl

/-- Restrict a cochain to strictly increasing tuples. -/
def ores (n : ℕ) : F.ocochain K n →ₗ[R] F.cochain K n where
  toFun := CechCochains.pi K.U F.cechAb n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ores_apply (n : ℕ) (c : F.ocochain K n) (s : K.Idx n) : F.ores K n c s = c s.val := rfl

/-- The signed extension of Stacks 01FJ respects the base scalar action. -/
def oext (n : ℕ) : F.cochain K n →ₗ[R] F.ocochain K n where
  toFun := CechCochains.c K.U F.cechAb n
  map_add' := map_add _
  map_smul' a z := by
    funext t
    let extend : F.cochain K n →+ F.ocochain K n := CechCochains.c K.U F.cechAb n
    change extend (a • z) t = a • extend z t
    by_cases ht : Function.Injective t
    · have eval (w : F.cochain K n) :
          extend w t = ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
            F.res (CechCochains.inter_comp_perm (X := TopCat.of V) K.U t (Tuple.sort t)).ge
              (w ⟨t ∘ Tuple.sort t, CechCochains.strictMono_sort t ht⟩) :=
        CechCochains.c_apply_injective K.U F.cechAb w t ht
      erw [eval, eval, Pi.smul_apply, map_smul, smul_comm]
      rfl
    · have vanish (w : F.cochain K n) : extend w t = 0 :=
        CechCochains.c_apply_not_injective K.U F.cechAb w t ht
      rw [vanish, vanish, smul_zero]

theorem ores_od (n : ℕ) (c : F.ocochain K n) :
    F.ores K (n + 1) (Stacks.CechKunneth.d F.cechBasePresheaf K.U n c) = F.d K n (F.ores K n c) :=
      rfl

variable {R' : Type u} [CommRing R'] {X Y : Scheme.{u}} {πX : X ⟶ Spec (.of R')} {πY : Y ⟶ Spec
  (.of R)}

/-- Pull back a tuple-indexed structure-sheaf cochain along a map of ordered covers. -/
def ounitPullback (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι →
  𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (c : (unit πY).ocochain 𝒦 n) : (unit πX).ocochain 𝒲 n :=
  fun t => (h.appLE _ _ (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t)).hom (c (lam ∘ t))

theorem ounitPullback_apply (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (c : (unit πY).ocochain 𝒦 n) (t : 𝒲.OIdx n) :
    ounitPullback (πX := πX) h 𝒲 𝒦 lam hlam n c t =
      (X.presheaf.map (homOfLE (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam t)).op).hom
        ((h.app (Stacks.CechKunneth.inter 𝒦.U (lam ∘ t))).hom (c (lam ∘ t))) :=
  rfl

end OModulePresheaf

end AlgebraicGeometry
