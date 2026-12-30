/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Trace

/-!
# Invariance of the relative lifting problem under deformation

Use path lifting and endpoint adjustment for the two restriction
maps. The resulting homotopy fixes the prescribed boundary pointwise.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CellLift

variable {X Y : SSet.{u}} {E F : TopCat.{u}}

/-- Transfer a lift up to relative homotopy to the start of a deformation. -/
theorem deform (i : X ⟶ Y) [Mono i] (w : E ⟶ F)
    {f f' : C(|X|, E)} {g g' : C(|Y|, F)} (K : Path f f') (P : Path g g')
    (hP : ∀ t a, P t (SSet.toTop.map i a) = w (K t a))
    (l : C(|Y|, E)) (hl : ∀ a, l (SSet.toTop.map i a) = f' a)
    (hr : (w.hom.comp l).HomotopicRel g' (Set.range (SSet.toTop.map i))) :
    ∃ e : C(|Y|, E), (∀ a, e (SSet.toTop.map i a) = f a) ∧
      (w.hom.comp e).HomotopicRel g (Set.range (SSet.toTop.map i)) := by
  obtain ⟨H⟩ := hr
  obtain ⟨e, he, T, hT⟩ := reverse_trace (CW.restriction i E) (CW.restriction i F)
    ⟨w.hom.comp, continuous_postcomp w.hom⟩ ⟨w.hom.comp, continuous_postcomp w.hom⟩
    (fun _ ↦ rfl) K P (fun t ↦ ContinuousMap.ext (hP t)) l (ContinuousMap.ext hl)
    (CW.path H.toHomotopy) (fun t ↦ ContinuousMap.ext fun a ↦
      (H.eq_fst t (Set.mem_range_self a)).trans (congrArg w (hl a)))
  refine ⟨e, DFunLike.congr_fun he, ⟨⟨CW.homotopy (Z := F) T, ?_⟩⟩⟩
  rintro t _ ⟨a, rfl⟩
  exact (DFunLike.congr_fun (hT t) a).trans (congrArg w (DFunLike.congr_fun he a).symm)

end EtaleHomotopy.CellLift
