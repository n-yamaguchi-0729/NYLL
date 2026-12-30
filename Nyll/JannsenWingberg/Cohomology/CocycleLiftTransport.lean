/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.IntegralCocycleSplitting
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLinearLifts

/-! # Transport of cocycle lifts between cohomologous representatives -/

public section

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation
open ClassFieldTower.ProP ClassFieldTower.Cohomology
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u v

variable {p : ℕ}
variable {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
variable {U : Type v} [Group U] [TopologicalSpace U]

/-- Changing a cocycle representative preserves the kernel values of a lift. -/
theorem exists_cocycleLift_of_class_eq (q : U →ₜ* Q)
    {z w : trivialZModPCocyclesLifted p Q 2}
    (h : ContinuousCohomology.π (trivialZModPLifted p Q) 2 z =
      ContinuousCohomology.π (trivialZModPLifted p Q) 2 w)
    (l : U →ₜ* H2CocycleExtension z) (hl : (H2CocycleExtension.projection z).comp l = q) :
    ∃ l' : U →ₜ* H2CocycleExtension w,
      (H2CocycleExtension.projection w).comp l' = q ∧
      ∀ n : q.toMonoidHom.ker, (l' n).left = (l n).left := by
  let d := w - z
  have hd : ContinuousCohomology.π (trivialZModPLifted p Q) 2 d = 0 := by
    change ContinuousCohomology.π (trivialZModPLifted p Q) 2 (w - z) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (exists_integralCocycleSection_iff_class_eq_zero d).mpr hd
  have hRight (x : U) : (l x).right = q x := DFunLike.congr_fun hl x
  have hkRight (x : Q) : (k x).right = x := DFunLike.congr_fun hk x
  have hNorm (g h : Q) : normalizedCocycle w g h =
      normalizedCocycle z g h + normalizedCocycle d g h := by
    rw [← normalizedCocycle_add]
    congr 1
    change w = z + (w - z)
    abel
  let b (x : U) : A p := (l x).left + (k (q x)).left
  have hB : Continuous b :=
    (continuous_fst.comp ((H2CocycleExtension.toProdHomeomorph z).continuous.comp
      l.continuous_toFun)).add (continuous_fst.comp
        ((H2CocycleExtension.toProdHomeomorph d).continuous.comp
          (k.continuous_toFun.comp q.continuous_toFun)))
  let l' : U →ₜ* H2CocycleExtension w :=
    { toFun := fun x => ⟨b x, q x⟩
      map_one' := by
        apply H2CocycleExtension.ext
        · change (l 1).left + (k (q 1)).left = 0
          rw [map_one l, map_one q, map_one k]
          exact zero_add 0
        · exact map_one q
      map_mul' := by
        intro x y
        apply H2CocycleExtension.ext
        · change b (x * y) = b x + b y + normalizedCocycle w (q x) (q y)
          change (l (x * y)).left + (k (q (x * y))).left = _
          rw [map_mul l, map_mul q, map_mul k]
          change (l x).left + (l y).left + normalizedCocycle z (l x).right (l y).right +
            ((k (q x)).left + (k (q y)).left +
              normalizedCocycle d (k (q x)).right (k (q y)).right) = _
          rw [hRight, hRight, hkRight, hkRight, hNorm]
          change _ = ((l x).left + (k (q x)).left) + ((l y).left + (k (q y)).left) + _
          abel
        · exact map_mul q x y
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact hB.prodMk q.continuous_toFun }
  refine ⟨l', ?_, fun n => ?_⟩
  · ext x
    rfl
  · change (l n).left + (k (q n)).left = (l n).left
    have hn : q n = 1 := MonoidHom.mem_ker.mp n.property
    rw [hn, map_one k]
    exact add_zero _

end JannsenWingberg
