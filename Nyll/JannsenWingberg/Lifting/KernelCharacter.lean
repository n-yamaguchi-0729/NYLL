/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Cohomology.RelativeNakayama
public import Nyll.JannsenWingberg.Lifting.CofinalCharacterStabilizer

/-! # Detecting a nontrivial kernel over a tame marking

Relative pro-`p` Nakayama supplies an invariant nontrivial character of a closed normal
subgroup of the wild kernel. The open stabilizer construction then retains this character
on an open subgroup pulled back from the tame target.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {T : Type v} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]

/-- A nontrivial closed normal subgroup of the wild kernel has a nontrivial character
fixed by the preimage of an open normal subgroup of the tame target. -/
theorem exists_nontrivial_cofinal_kernel_character (p : ℕ) [Fact p.Prime]
    (π : G →ₜ* T) (hπ : Function.Surjective π)
    (hP : HasPGroupOpenNormalBasis p π.toMonoidHom.ker)
    (R : ClosedSubgroup G) [R.Normal]
    (hR : (R : Subgroup G) ≤ π.toMonoidHom.ker) (hne : (R : Subgroup G) ≠ ⊥) :
    ∃ χ : R →ₜ* Multiplicative (ZMod p), χ ≠ 1 ∧
      ∃ J : OpenNormalSubgroup T, ∀ g : G, π g ∈ (J : Subgroup T) → ∀ r : R,
        χ (MulAut.conjNormal g r) = χ r := by
  let P := π.toMonoidHom.ker
  let N : ClosedSubgroup P :=
    { toSubgroup := (R : Subgroup G).subgroupOf P
      isClosed' := R.isClosed'.preimage continuous_subtypeVal }
  let : N.Normal := Subgroup.Normal.comap (inferInstance : R.Normal) P.subtype
  let B : ClosedSubgroup P := ⟨⊥, isClosed_singleton⟩
  let : B.Normal := inferInstanceAs ((⊥ : Subgroup P).Normal)
  have hstrict : B < N := by
    apply lt_of_le_of_ne
    · change (⊥ : Subgroup P) ≤ (N : Subgroup P)
      exact bot_le
    · intro he
      apply hne
      apply le_antisymm _ bot_le
      intro r hr
      have hn : (⟨r, hR hr⟩ : P) ∈ N := hr
      rw [← he] at hn
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hn))
  let : CompactSpace P := isCompact_iff_compactSpace.mp
    (ContinuousMonoidHom.isClosed_ker π).isCompact
  obtain ⟨ψ, hψ, _, hψInv⟩ := ClassFieldTower.ProP.relativeNakayama_character hP B N hstrict
  let i : R →ₜ* N :=
    { toFun := fun r => ⟨⟨r.val, hR r.property⟩, r.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk (fun r => hR r.property)).subtype_mk
        (fun r => r.property) }
  let χ := ψ.comp i
  have hχ : χ ≠ 1 := by
    intro htriv
    apply hψ
    apply _root_.ContinuousMonoidHom.ext
    intro n
    let r : R := ⟨n.val.val, n.property⟩
    exact DFunLike.congr_fun htriv r
  refine ⟨χ, hχ, exists_openNormal_target_invariant_character π hπ R χ ?_⟩
  intro g hg r
  exact hψInv ⟨g, hg⟩ (i r)

end JannsenWingberg
