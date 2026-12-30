/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Collapse

/-!
# The cubical boundary as a based top face

The map collapsing all complementary faces to the origin is homotopic
to the identity. Thus precomposition reduces a boundary extension problem
to one with constant complementary faces.
-/

@[expose] public section

noncomputable section

open scoped unitInterval

namespace EtaleHomotopy.CellLift.Surface

open Higher.Collar

variable {n : ℕ}

theorem continuous_product {X : Type*} [TopologicalSpace X] {a b : X → I}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x ↦ a x * b x) :=
  (ha.subtypeVal.mul hb.subtypeVal).subtype_mk _

theorem altitude_cont : Continuous (fun z : Box (n + 1) ↦
    z 0 * σ (clip (2 * (pressure (tail z)).val))) :=
  continuous_product (continuous_apply 0) (unitInterval.continuous_symm.comp
    (continuous_clip.comp (continuous_const.mul
      (continuous_pressure.comp continuous_tail).subtypeVal)))

theorem amount_cont : Continuous (fun z : Box (n + 1) ↦
    max (σ (z 0)) (clip (2 * (pressure (tail z)).val - 1))) :=
  (unitInterval.continuous_symm.comp (continuous_apply 0)).max (continuous_clip.comp
    ((continuous_const.mul (continuous_pressure.comp continuous_tail).subtypeVal).sub
      continuous_const))

/-- The collapse map is the restriction of a continuous map on the entire cube. -/
def collapseBox : C(Box (n + 1), Box (n + 1)) :=
  ⟨fun z ↦ join (z 0 * σ (clip (2 * (pressure (tail z)).val)))
    (fun i ↦ mix (1 * max (σ (z 0)) (clip (2 * (pressure (tail z)).val - 1)))
      (spread (tail z) i) 0), continuous_join altitude_cont (continuous_pi fun i ↦
        continuous_mix (continuous_product continuous_const amount_cont)
          ((continuous_apply i).comp (continuous_spread.comp continuous_tail)) continuous_const)⟩

theorem continuous_widen : Continuous (fun p : I × Surface n ↦ widen p.1 p.2) := by
  unfold widen
  refine Continuous.subtype_mk (continuous_join ?_ (continuous_pi fun i ↦ ?_)) _
  · exact (continuous_apply 0).comp (continuous_subtypeVal.comp continuous_snd)
  · have h := continuous_tail.comp ((continuous_subtypeVal (p := (· ∈ Surface n))).comp
      (continuous_snd (X := I)))
    exact continuous_mix continuous_fst ((continuous_apply i).comp h)
      ((continuous_apply i).comp (continuous_spread.comp h))

theorem continuous_lower : Continuous (fun p : I × Surface n ↦ lower p.1 p.2) := by
  unfold lower
  refine Continuous.subtype_mk (continuous_join ?_ ?_) _
  · refine continuous_mix continuous_fst ?_ ?_
    · exact (continuous_apply 0).comp (continuous_subtypeVal.comp continuous_snd)
    · exact altitude_cont.comp (continuous_subtypeVal.comp continuous_snd)
  · exact continuous_spread.comp
      (continuous_tail.comp (continuous_subtypeVal.comp continuous_snd))

theorem continuous_squash : Continuous (fun p : I × Surface n ↦ squash p.1 p.2) := by
  unfold squash
  refine Continuous.subtype_mk (continuous_join ?_ (continuous_pi fun i ↦ ?_)) _
  · exact altitude_cont.comp (continuous_subtypeVal.comp continuous_snd)
  · refine continuous_mix ?_ ?_ continuous_const
    · exact continuous_product continuous_fst
        (amount_cont.comp (continuous_subtypeVal.comp continuous_snd))
    · exact (continuous_apply i).comp (continuous_spread.comp
        (continuous_tail.comp (continuous_subtypeVal.comp continuous_snd)))

/-- Collapse the complementary faces of the cube boundary. -/
def collapse : C(Surface n, Surface n) :=
  ⟨squash 1, continuous_squash.comp (continuous_const.prodMk continuous_id)⟩

/-- The map collapsing the complementary faces is homotopic to the identity. -/
def homotopy : (ContinuousMap.id (Surface n)).Homotopy collapse := by
  let w : C(Surface n, Surface n) :=
    ⟨widen 1, continuous_widen.comp (continuous_const.prodMk continuous_id)⟩
  let l : C(Surface n, Surface n) :=
    ⟨lower 1, continuous_lower.comp (continuous_const.prodMk continuous_id)⟩
  have h₀ (z : Surface n) : widen 0 z = z := by
    apply Subtype.ext
    change join (z.val 0) (fun i ↦ mix 0 (tail z.val i) _) = z.val
    simp only [mix_zero, join_head]
  have h₁ (z : Surface n) : lower 0 z = widen 1 z := by
    apply Subtype.ext
    change join (mix 0 (z.val 0) _) _ = join (z.val 0) (fun i ↦ mix 1 _ _)
    simp only [mix_zero, mix_one]
  have h₂ (z : Surface n) : squash 0 z = lower 1 z := by
    apply Subtype.ext
    change join _ (fun i ↦ mix (0 * amount z) _ _) = join (mix 1 _ _) _
    simp only [zero_mul, mix_zero, mix_one]
  let H : (ContinuousMap.id _).Homotopy w :=
    ⟨⟨_, continuous_widen⟩, h₀, fun _ ↦ rfl⟩
  let K : w.Homotopy l := ⟨⟨_, continuous_lower⟩, h₁, fun _ ↦ rfl⟩
  let L : l.Homotopy collapse := ⟨⟨_, continuous_squash⟩, h₂, fun _ ↦ rfl⟩
  exact (H.trans K).trans L

end EtaleHomotopy.CellLift.Surface
