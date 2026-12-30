/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback

/-! # Functoriality of pullback on alternating cochains -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

theorem oext_unitPullback
    {R S : Type u} [CommRing R] [CommRing S] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R)) (h : X ⟶ Y)
    (W : X.OrderedAffineCover) (K : Y.OrderedAffineCover)
    (f : W.ι → K.ι) (le : ∀ i, W.U i ≤ h ⁻¹ᵁ K.U (f i))
    (n : ℕ) (z : (unit πY).cochain K n) :
    (unit πX).oext W n (unitPullback (πX := πX) h W K f le n z) =
      ounitPullback (πX := πX) h W K f le n ((unit πY).oext K n z) := by
  let A := unit πX
  let B := unit πY
  let y := ounitPullback (πX := πX) h W K f le n (B.oext K n z)
  have alt := CechCochains.c_isAlternating K.U B.cechAb n z
  refine CechCochains.c_pi_of_isAlternating W.U A.cechAb n y ⟨?_, ?_⟩
  · intro t ht
    have duplicates : ¬ Function.Injective (f ∘ t) :=
      fun hf => ht (fun _ _ e => hf (congrArg f e))
    change ounitPullback (πX := πX) h W K f le n ((unit πY).oext K n z) t = 0
    rw [ounitPullback_along]
    exact (congrArg (along πX πY h (W.ointer_le_preimage_ointer_comp h K f le t))
      (alt.1 (f ∘ t) duplicates)).trans (map_zero _)
  · intro t i j hij
    let σ := Equiv.swap i j
    let a := (CechCochains.inter_comp_perm (X := TopCat.of X) W.U t σ).le
    let b := (CechCochains.inter_comp_perm (X := TopCat.of Y) K.U (f ∘ t) σ).le
    have swap : B.oext K n z (f ∘ (t ∘ σ)) = -B.res b (B.oext K n z (f ∘ t)) :=
      alt.2 (f ∘ t) i j hij
    let e := W.ointer_le_preimage_ointer_comp h K f le (n := n)
    change along πX πY h (e (t ∘ σ)) (B.oext K n z (f ∘ (t ∘ σ))) =
      -A.res a (along πX πY h (e t) (B.oext K n z (f ∘ t)))
    erw [swap, map_neg]
    exact congrArg Neg.neg (res_along (πX := πX) (πY := πY) h (e (t ∘ σ)) (e t) a b _).symm

theorem unitPullback_comp
    {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R''] {X Y Z : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R'')) (πY : Y ⟶ Spec (CommRingCat.of R')) (πZ : Z ⟶ Spec
      (CommRingCat.of R))
    (g : X ⟶ Y) (h : Y ⟶ Z)
    (𝒲 : X.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover) (𝒦 : Z.OrderedAffineCover)
    (mu : 𝒲.ι → 𝒱.ι) (lam : 𝒱.ι → 𝒦.ι)
    (hmu : ∀ w, 𝒲.U w ≤ g ⁻¹ᵁ 𝒱.U (mu w)) (hlam : ∀ v, 𝒱.U v ≤ h ⁻¹ᵁ 𝒦.U (lam v))
    (hcomp : ∀ w, 𝒲.U w ≤ (g ≫ h) ⁻¹ᵁ 𝒦.U ((lam ∘ mu) w))
    (n : ℕ) (z : (OModulePresheaf.unit πZ).cochain 𝒦 n) :
    OModulePresheaf.unitPullback (πX := πX) g 𝒲 𝒱 mu hmu n
        (OModulePresheaf.unitPullback (πX := πY) h 𝒱 𝒦 lam hlam n z) =
      OModulePresheaf.unitPullback (πX := πX) (g ≫ h) 𝒲 𝒦 (lam ∘ mu) hcomp n z := by
  change (unit πX).ores 𝒲 n (ounitPullback (πX := πX) g 𝒲 𝒱 mu hmu n
    ((unit πY).oext 𝒱 n (unitPullback (πX := πY) h 𝒱 𝒦 lam hlam n z))) = _
  rw [oext_unitPullback]
  funext s
  let v := mu ∘ s.val
  let t := lam ∘ v
  let a := 𝒲.ointer_le_preimage_ointer_comp g 𝒱 mu hmu s.val
  let b := 𝒱.ointer_le_preimage_ointer_comp h 𝒦 lam hlam v
  exact congrArg (fun f : Γ(Z, Stacks.CechKunneth.inter 𝒦.U t) ⟶ Γ(X, 𝒲.inter s) =>
      f.hom ((unit πZ).oext 𝒦 n z t)) (Scheme.Hom.appLE_comp_appLE g h _ _ _ b a)

theorem unitPullback_unitPullback_sub_mem_of_d_eq_zero
    {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R''] {X Y Z : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R'')) (πY : Y ⟶ Spec (CommRingCat.of R')) (πZ : Z ⟶ Spec
      (CommRingCat.of R))
    (h : X ⟶ Y) (h' : Y ⟶ Z) (h'' : X ⟶ Z) (hh : h'' = h ≫ h')
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (𝒦' : Z.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (lam' : 𝒦.ι → 𝒦'.ι) (lam'' : 𝒲.ι → 𝒦'.ι) (hlc : lam'' = lam' ∘ lam)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (hlam' : ∀ i, 𝒦.U i ≤ h' ⁻¹ᵁ 𝒦'.U (lam' i))
    (hlam'' : ∀ w, 𝒲.U w ≤ h'' ⁻¹ᵁ 𝒦'.U (lam'' w))
    (n : ℕ) (z : (OModulePresheaf.unit πZ).cochain 𝒦' n) (_hz : (OModulePresheaf.unit πZ).d 𝒦' n z =
      0) :
    OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n (OModulePresheaf.unitPullback (πX :=
      πY) h' 𝒦 𝒦' lam' hlam' n z) -
        OModulePresheaf.unitPullback (πX := πX) h'' 𝒲 𝒦' lam'' hlam'' n z
      ∈ (show Submodule R'' ((OModulePresheaf.unit πX).cochain 𝒲 n) from
          match n with
          | 0 => ⊥
          | m + 1 => LinearMap.range ((OModulePresheaf.unit πX).d 𝒲 m)) := by
  subst h'' lam''
  rw [unitPullback_comp πX πY πZ h h' 𝒲 𝒦 𝒦' lam lam' hlam hlam' hlam'' n z, sub_self]
  exact Submodule.zero_mem _

end AlgebraicGeometry.OModulePresheaf
