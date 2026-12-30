/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderExact
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderAcyclic

/-!
# The relative cylinder degree shift

The kernel of restriction to the last end is the complex for the
pair with both ends. Since the middle complex is acyclic, the
connecting map gives the degree shift isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

open RelativeCylinder

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X)

/-- The relative cylinder short complex with final-end restriction. -/
def relativeCylinderSequence : ShortComplex (CochainComplex Ab.{u} ℕ) :=
  let M := L.pullback (fst X Δ[1])
  let p : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₁
  M.relativeKernelSequence (side i).ι (near i).ι (L := L) i p
    (fun _ v hv ↦ (L.mem_relativeGroup_iff i _).mpr fun a ↦
      (M.normalizedEval_pull SSet.ι₁ v (i.app _ a)).trans
        ((M.mem_relativeGroup_iff (near i).ι _).mp hv ((endInNear i).app _ a)))
    (fun _ v ↦ L.mem_relativeSide_iff i v)

theorem relativeCylinderSequence_shortExact : (L.relativeCylinderSequence i).ShortExact := by
  unfold relativeCylinderSequence
  apply relativeKernelSequence_shortExact
  exact fun _ v ↦ ⟨L.cylinderEndExtension v.val, L.cylinderEndExtension_mem i v,
    L.restrictNormalized_cylinderEndExtension₁ v.val⟩

/-- The suspension isomorphism for relative local cohomology, realized by adding the two ends
of the cylinder to the side over the subspace. -/
def relativeCylinderShift (n : ℕ) :
    L.relativeCohomology i n ≅ (L.pullback (fst X Δ[1])).relativeCohomology (side i).ι (n + 1) :=
  (L.relativeCylinderSequence_shortExact i).δIso n (n + 1) rfl
    (L.isZero_relativeNear i n) (L.isZero_relativeNear i (n + 1))

end EtaleHomotopy.LocalSystem
