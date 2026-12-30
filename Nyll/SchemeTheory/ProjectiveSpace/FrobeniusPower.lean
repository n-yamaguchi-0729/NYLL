/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.AmplePower
public import StacksFrontier.AlgebraicGeometry.Picard.FrobeniusTorsion
import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic

/-!
# Frobenius on a line bundle defined over the ground scheme

Only the map on the ground scheme needs to be absolute Frobenius.
This is useful for the Frobenius which fixes the geometric base field
after a change of scalars.
-/

public section

universe u

open CategoryTheory Stacks.Picard Stacks.Frobenius

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {L : X.Modules} (hL : IsInvertible L)

private theorem picardClass_pullback (g : Y ⟶ X) :
    Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf
        ((pullback g).obj L) (hL.pullback g).stacksLine =
      schemePullbackClass g
        (Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L hL.stacksLine) := by
  refine Eq.trans ?_ (pullbackClass_classOf g.toLRSHom.toShHom L hL.stacksLine).symm
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
    ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso g).app L⟩

private theorem picardClass_frobenius (g : Y ⟶ X) (φ : Y ⟶ Y)
    (p : ℕ) [Fact p.Prime] (hX : IsInCharacteristic X p) (r : ℕ)
    (hφ : φ ≫ g = g ≫ absoluteFrobeniusPow X p hX r) (x : ofScheme X) :
    schemePullbackClass φ (schemePullbackClass g x) =
      ((p ^ r : ℕ) : ℤ) • schemePullbackClass g x := by
  rw [schemePullbackClass_comp, hφ, ← schemePullbackClass_comp,
    schemePullbackClass_absoluteFrobeniusPow_eq_zsmul, Nat.cast_pow]
  exact map_zsmul (schemePullbackClassHom g) _ _

private theorem nonempty_iso_tensorPow_of_picardClass {M : X.Modules}
    (hM : IsInvertible M) (d : ℕ)
    (h : Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf M hM.stacksLine =
      (d : ℤ) • Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L hL.stacksLine) :
    Nonempty (M ≅ L.tensorPow d) := by
  have : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  obtain ⟨e⟩ := nonempty_tensorPowModule_iso L d
  obtain ⟨b⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp
    (h.trans (Stacks.SheafOfModules.picardClass_schemeTensorPower X L hL.stacksLine d).symm)
  exact ⟨b ≪≫ Stacks.PowerFamilyBridge.tensorPowerModuleIso X L d ≪≫ e⟩

include hL in
/-- Pullback of a line bundle from the ground scheme along a lift of
iterated Frobenius is its corresponding positive tensor power. -/
theorem nonempty_pullback_iso_tensorPow_of_frobenius (g : Y ⟶ X) (φ : Y ⟶ Y)
    (p : ℕ) [Fact p.Prime] (hX : IsInCharacteristic X p) (r : ℕ)
    (hφ : φ ≫ g = g ≫ absoluteFrobeniusPow X p hX r) :
    Nonempty ((pullback φ).obj ((pullback g).obj L) ≅ ((pullback g).obj L).tensorPow (p ^ r)) := by
  apply nonempty_iso_tensorPow_of_picardClass (hL.pullback g) ((hL.pullback g).pullback φ)
  refine (picardClass_pullback (hL.pullback g) φ).trans ?_
  exact (congrArg (schemePullbackClass φ) (picardClass_pullback hL g)).trans
    ((picardClass_frobenius g φ p hX r hφ _).trans
      (congrArg (fun x : ofScheme Y => ((p ^ r : ℕ) : ℤ) • x) (picardClass_pullback hL g).symm))

end AlgebraicGeometry.Scheme.Modules
