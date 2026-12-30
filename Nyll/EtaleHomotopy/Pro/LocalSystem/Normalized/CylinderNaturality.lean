/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderSequence
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderMap
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeNaturality

/-!
# Naturality of the relative cylinder shift

A map of pairs induces a map between the two short exact cylinder
sequences. The resulting shift carries pullback on relative cohomology
to pullback for the enlarged pair, including vanishing after refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

open RelativeCylinder

variable {A X A' X' : SSet.{u}} (L : LocalSystem X Ab.{u})
  {i : A ⟶ X} {i' : A' ⟶ X'} {a : A' ⟶ A} {b : X' ⟶ X}
  (s : CommSq a i' i b)

theorem relativeEndRestriction_naturality :
    (L.pullback (fst X Δ[1])).relativePull (nearSquare s) ≫
        (L.pullback b).relativeEndRestriction i' =
      L.relativeEndRestriction i ≫ L.relativePull s := by
  let M := L.pullback (fst X Δ[1])
  have e : CommSq b SSet.ι₁ SSet.ι₁ (b ▷ Δ[1]) := ⟨rfl⟩
  apply HomologicalComplex.Hom.ext
  funext n
  have h := congrArg (fun k ↦ k.f n) (M.restrictNormalized_square e)
  exact ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom h v.val)

/-- The map of the two short exact sequences for the cylinder construction. -/
def relativeCylinderSequencePull :
    L.relativeCylinderSequence i ⟶ (L.pullback b).relativeCylinderSequence i' := by
  let M := L.pullback (fst X Δ[1])
  let N := (L.pullback b).pullback (fst X' Δ[1])
  let p : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₁
  let q : N.normalizedCochains ⟶ (L.pullback b).normalizedCochains := N.restrictNormalized SSet.ι₁
  let e : CommSq b SSet.ι₁ SSet.ι₁ (b ▷ Δ[1]) := ⟨rfl⟩
  exact M.relativeKernelSequencePull (L := L) (sideSquare s) (nearSquare s) s p q _ _
    (M.restrictNormalized_square e) (fun _ v ↦ L.mem_relativeSide_iff i v)
    (fun _ v ↦ (L.pullback b).mem_relativeSide_iff i' v)

theorem relativeCylinderShift_naturality (n : ℕ) :
    (L.relativeCylinderShift i n).hom ≫
        (L.pullback (fst X Δ[1])).relativeCohomologyPull (sideSquare s) (n + 1) =
      L.relativeCohomologyPull s n ≫ ((L.pullback b).relativeCylinderShift i' n).hom :=
  HomologySequence.δ_naturality (L.relativeCylinderSequencePull s)
    (L.relativeCylinderSequence_shortExact i)
    ((L.pullback b).relativeCylinderSequence_shortExact i') n (n + 1) rfl

/-- Refinement kills a cylinder class precisely when it kills its desuspension. -/
theorem relativeCylinderShift_pull_eq_zero_iff {n : ℕ}
    (x : (L.pullback (fst X Δ[1])).relativeCohomology (side i).ι (n + 1)) :
    (L.pullback (fst X Δ[1])).relativeCohomologyPull (sideSquare s) (n + 1) x = 0 ↔
      L.relativeCohomologyPull s n ((L.relativeCylinderShift i n).inv x) = 0 := by
  let e := L.relativeCylinderShift i n
  let d := (L.pullback b).relativeCylinderShift i' n
  let g := (L.pullback (fst X Δ[1])).relativeCohomologyPull (sideSquare s) (n + 1)
  have h : g x = d.hom (L.relativeCohomologyPull s n (e.inv x)) :=
    (congrArg g (ConcreteCategory.congr_hom e.inv_hom_id x)).symm.trans
      (ConcreteCategory.congr_hom (L.relativeCylinderShift_naturality s n) (e.inv x))
  exact (Iff.of_eq (congrArg₂ Eq h (map_zero d.hom.hom).symm)).trans
    ((AddCommGrpCat.mono_iff_injective d.hom).mp inferInstance).eq_iff

end EtaleHomotopy.LocalSystem
