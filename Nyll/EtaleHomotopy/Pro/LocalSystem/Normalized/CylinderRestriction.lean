/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Cylinder
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderPairMap
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePull

/-!
# Restriction at the final end of a relative cylinder

A cochain vanishing on the side and the initial end restricts to a
relative cochain on the final end. Its kernel consists of cochains
vanishing on the side and both ends. Extension from the final end
respects these relative conditions.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {A X : SSet.{u}}

namespace RelativeCylinder

variable (i : A ⟶ X)

/-- The final end over the subspace belongs to the cylinder side. -/
def endInNear : A ⟶ (near i).toSSet :=
  SSet.Subcomplex.lift (i ≫ SSet.ι₁) (by
    rintro m _ ⟨a, rfl⟩
    exact Or.inl ⟨SSet.ι₁.app m a, rfl⟩)

theorem endSquare : CommSq (endInNear i) i (near i).ι SSet.ι₁ := ⟨rfl⟩

end RelativeCylinder

namespace LocalSystem

open RelativeCylinder

variable (L : LocalSystem X Ab.{u}) (i : A ⟶ X) {n : ℕ}

theorem mem_relativeSide_iff
    (v : (L.pullback (fst X Δ[1])).normalizedCochains.X n) :
    v ∈ (L.pullback (fst X Δ[1])).relativeGroup (side i).ι n ↔
      v ∈ (L.pullback (fst X Δ[1])).relativeGroup (near i).ι n ∧
        ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n v = 0 := by
  rw [mem_relativeGroup_iff, mem_relativeGroup_iff, restrictNormalized_eq_zero_iff]
  constructor
  · intro h
    exact ⟨fun x ↦ h ⟨x.val, Or.inl x.property⟩,
      fun y ↦ h ⟨SSet.ι₁.app _ y, Or.inr ⟨y, rfl⟩⟩⟩
  · rintro ⟨h, g⟩ ⟨x, hx⟩
    rcases hx with hx | ⟨y, rfl⟩
    · exact h ⟨x, hx⟩
    · exact g y

/-- Extending a relative cochain from the final end respects the side condition. -/
theorem cylinderEndExtension_mem (v : (L.relativeCochains i).X n) :
    L.cylinderEndExtension v.val ∈ (L.pullback (fst X Δ[1])).relativeGroup (near i).ι n := by
  let M := L.pullback (fst X Δ[1])
  refine (M.mem_relativeGroup_iff _ _).mpr ?_
  rintro ⟨x, hx⟩
  rcases hx with ⟨a, rfl⟩ | ⟨y, rfl⟩
  · have h : M.normalizedEval ((i ▷ Δ[1]).app _ a)
        ((L.restrictNormalized (fst X Δ[1])).f n v.val) = 0 :=
      (L.normalizedEval_pull _ v.val _).trans ((L.mem_relativeGroup_iff i v.val).mp v.property a.1)
    rw [cylinderEndExtension, normalizedEval_ofValues]
    erw [h, ite_self]
    rfl
  · exact (M.restrictNormalized_eq_zero_iff SSet.ι₀ _).mp
      (L.restrictNormalized_cylinderEndExtension₀ v.val) y

/-- Restrict a cochain map preserving the two subgroups of relative cochains. -/
def relativeCochainsMap {Y B : SSet.{u}} {M : LocalSystem Y Ab.{u}} (j : B ⟶ Y)
    (f : L.normalizedCochains ⟶ M.normalizedCochains)
    (h : ∀ k, ∀ v ∈ L.relativeGroup i k, f.f k v ∈ M.relativeGroup j k) :
    L.relativeCochains i ⟶ M.relativeCochains j where
  f k := AddCommGrpCat.ofHom
    (((f.f k).hom.comp (L.relativeGroup i k).subtype).codRestrict
      (M.relativeGroup j k) fun v ↦ h k v.val v.property)
  comm' k l _ := ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom (f.comm k l) v.val)

/-- Inclusion of cochains vanishing at both ends among those vanishing at the initial end. -/
def relativeSideInclusion :
    (L.pullback (fst X Δ[1])).relativeCochains (side i).ι ⟶
      (L.pullback (fst X Δ[1])).relativeCochains (near i).ι :=
  let M := L.pullback (fst X Δ[1])
  M.relativeCochainsMap (side i).ι (M := M) (near i).ι (𝟙 _)
    (fun _ _ h ↦ ((L.mem_relativeSide_iff i _).mp h).1)

/-- Restricting a relative cylinder cochain to its final end. -/
def relativeEndRestriction :
    (L.pullback (fst X Δ[1])).relativeCochains (near i).ι ⟶ L.relativeCochains i :=
  let M := L.pullback (fst X Δ[1])
  let e : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₁
  M.relativeCochainsMap (near i).ι (M := L) i e (fun _ v hv ↦
    (L.mem_relativeGroup_iff i _).mpr fun a ↦
      (M.normalizedEval_pull SSet.ι₁ v (i.app _ a)).trans
        ((M.mem_relativeGroup_iff (near i).ι _).mp hv ((endInNear i).app _ a)))

end LocalSystem

end EtaleHomotopy
