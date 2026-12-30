/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ResolutionCycles
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Cycles under a left exact functor

Applying a left exact functor to a cochain complex preserves the
cycles. This need not preserve the boundaries. We express the resulting
cohomology by a cokernel on the images of the original cycles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

open HomologicalComplex

noncomputable section

namespace Resolution

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L]
  (K : CochainComplex A ℕ) (i : ℕ)

/-- Apply a functor termwise to a cochain complex. -/
abbrev mapped : CochainComplex B ℕ :=
  (L.mapHomologicalComplex (.up ℕ)).obj K

/-- Left exact functors commute with cycles. -/
def cyclesIso : L.obj (K.cycles i) ≅ (mapped L K).cycles i :=
  (isLimitForkMapOfIsLimit' L _ (K.cyclesIsKernel i (i + 1) (CochainComplex.next ℕ i)))
    |>.conePointUniqueUpToIso
    ((mapped L K).cyclesIsKernel i (i + 1) (CochainComplex.next ℕ i))

@[reassoc]
theorem cyclesIso_hom_i :
    (cyclesIso L K i).hom ≫ (mapped L K).iCycles i = L.map (K.iCycles i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitForkMapOfIsLimit' L _ (K.cyclesIsKernel i (i + 1) (CochainComplex.next ℕ i)))
    ((mapped L K).cyclesIsKernel i (i + 1) (CochainComplex.next ℕ i))
    WalkingParallelPair.zero

@[reassoc]
theorem map_toCycles :
    L.map (K.toCycles i (i + 1)) ≫ (cyclesIso L K (i + 1)).hom =
      (mapped L K).toCycles i (i + 1) := by
  rw [← cancel_mono ((mapped L K).iCycles (i + 1)), Category.assoc, cyclesIso_hom_i,
    ← L.map_comp, toCycles_i, toCycles_i]
  rfl

@[reassoc]
theorem cyclesIso_naturality {M : CochainComplex A ℕ} (g : K ⟶ M) :
    (cyclesIso L K i).hom ≫ cyclesMap ((L.mapHomologicalComplex (.up ℕ)).map g) i =
      L.map (cyclesMap g i) ≫ (cyclesIso L M i).hom := by
  rw [← cancel_mono ((mapped L M).iCycles i), Category.assoc, cyclesMap_i, Category.assoc,
    cyclesIso_hom_i, ← L.map_comp, cyclesMap_i, L.map_comp, cyclesIso_hom_i_assoc]
  rfl

/-- The canonical quotient from the image of the original cycles. -/
abbrev π : L.obj (K.cycles i) ⟶ (mapped L K).homology i :=
  (cyclesIso L K i).hom ≫ (mapped L K).homologyπ i

theorem toCycles_π : L.map (K.toCycles i (i + 1)) ≫ π L K (i + 1) = 0 := by
  unfold π
  rw [map_toCycles_assoc, toCycles_comp_homologyπ]

@[reassoc]
theorem π_naturality {M : CochainComplex A ℕ} (g : K ⟶ M) :
    π L K i ≫ homologyMap ((L.mapHomologicalComplex (.up ℕ)).map g) i =
      L.map (cyclesMap g i) ≫ π L M i := by
  unfold π
  rw [Category.assoc, homologyπ_naturality, cyclesIso_naturality_assoc]

/-- The quotient kills precisely the image of the preceding differential. -/
def πIsCokernel :
    IsColimit (CokernelCofork.ofπ (π L K (i + 1)) (toCycles_π L K i)) := by
  let c := (mapped L K).homologyIsCokernel i (i + 1) (CochainComplex.prev_nat_succ i)
  have h {T : B} (f : L.obj (K.cycles (i + 1)) ⟶ T)
      (hf : L.map (K.toCycles i (i + 1)) ≫ f = 0) :
      ∃ g : (mapped L K).homology (i + 1) ⟶ T, π L K (i + 1) ≫ g = f := by
    obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' c ((cyclesIso L K (i + 1)).inv ≫ f) (by
      rw [← map_toCycles, Category.assoc, Iso.hom_inv_id_assoc, hf])
    change (mapped L K).homologyπ (i + 1) ≫ g = _ at hg
    exact ⟨g, by unfold π; rw [Category.assoc, hg, Iso.hom_inv_id_assoc]⟩
  exact CokernelCofork.IsColimit.ofπ _ _ (fun f hf ↦ (h f hf).choose)
    (fun f hf ↦ (h f hf).choose_spec)
    (fun f hf m hm ↦ (cancel_epi (π L K (i + 1))).mp
      (hm.trans (h f hf).choose_spec.symm))

end Resolution

end

end EtaleHomotopy
