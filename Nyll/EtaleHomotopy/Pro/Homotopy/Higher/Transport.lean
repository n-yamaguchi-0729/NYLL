/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Collar

/-!
# Moving the base point of a cubical loop

A path is inserted in the outer collar. A homotopy of loops having the
given path as common boundary trace determines precisely this transport
on the classes of its two ends.
-/

@[expose] public section

noncomputable section

open scoped unitInterval Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Higher.Collar

variable {N : Type} [Fintype N] [Nonempty N] {X : Type u} [TopologicalSpace X]
  {x y : X} (r : Path x y)

/-- Insert the initial part of a path on the outer collar. -/
def paste (p : Ω^ N X x) (t : I) (z : N → I) : X :=
  if radius z ≤ 1 / 2 then p (spread z) else r (t * depth z)

theorem paste_continuous {Z : Type*} [TopologicalSpace Z] {p : Z → Ω^ N X x}
    {t : Z → I} {z : Z → N → I} (hp : Continuous p) (ht : Continuous t)
    (hz : Continuous z) : Continuous (fun a ↦ paste r (p a) (t a) (z a)) := by
  unfold paste
  refine Continuous.if_le (by fun_prop)
    (r.continuous.comp (Continuous.subtype_mk
      (ht.subtypeVal.mul (continuous_depth.comp hz).subtypeVal) _))
    (continuous_radius.comp hz)
    continuous_const ?_
  intro a h
  change radius (z a) = _ at h
  rw [depth_zero h.le, mul_zero, r.source]
  exact (p a).property _ (spread_mem h.ge)

theorem paste_boundary (p : Ω^ N X x) (t : I) {z : N → I}
    (hz : z ∈ Cube.boundary N) : paste r p t z = r t := by
  have hd := depth_one hz
  have h : ¬ radius z ≤ 1 / 2 :=
    fun h ↦ zero_ne_one ((depth_zero h).symm.trans hd)
  unfold paste
  rw [ite_eq_right h, hd, mul_one]

/-- Change the base point of a cubical loop along a path. -/
def along (p : Ω^ N X x) : Ω^ N X y :=
  ⟨⟨paste r p 1, paste_continuous r continuous_const continuous_const continuous_id⟩,
    fun _ hz ↦ (paste_boundary r p 1 hz).trans r.target⟩

private def slice {p q : Ω^ N X x} (F : p.val.HomotopyRel q.val (Cube.boundary N))
    (t : I) : Ω^ N X x :=
  ⟨F.toHomotopy.curry t, fun z hz ↦
    (ContinuousMap.HomotopyRel.eq_fst F t hz).trans (p.property z hz)⟩

/-- Transport descends to based homotopy classes. -/
theorem along_homotopic {p q : Ω^ N X x} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (along r p) (along r q) := by
  obtain ⟨F⟩ := h
  have h₀ : slice F 0 = p := GenLoop.ext _ _ fun z ↦ F.apply_zero z
  have h₁ : slice F 1 = q := GenLoop.ext _ _ fun z ↦ F.apply_one z
  have hc : Continuous (slice F) := F.toHomotopy.curry.continuous.subtype_mk _
  exact ⟨{
    toFun := fun w ↦ paste r (slice F w.1) 1 w.2
    continuous_toFun := paste_continuous r (hc.comp continuous_fst) continuous_const continuous_snd
    map_zero_left := fun z ↦ congrArg (fun a ↦ paste r a 1 z) h₀
    map_one_left := fun z ↦ congrArg (fun a ↦ paste r a 1 z) h₁
    prop' := fun t z hz ↦
      (paste_boundary r _ 1 hz).trans (paste_boundary r p 1 hz).symm }⟩

/-- A homotopy with common boundary trace gives transport along that trace. -/
theorem along_of_homotopy {p : Ω^ N X x} {q : Ω^ N X y} (F : p.val.Homotopy q.val)
    (e : ∀ t z, z ∈ Cube.boundary N → F (t, z) = r t) :
    GenLoop.Homotopic q (along r p) := by
  refine ⟨{
    toFun := fun w ↦ F (mix w.1 1 (depth w.2),
      fun i ↦ mix w.1 (w.2 i) (spread w.2 i))
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    simp only [mix_zero, ContinuousMap.Homotopy.apply_one]
  · intro z
    change F (mix 1 1 (depth z), fun i ↦ mix 1 (z i) (spread z i)) = paste r p 1 z
    simp only [mix_one, paste, one_mul]
    split
    · next h => exact (congrArg (fun t ↦ F (t, spread z)) (depth_zero h)).trans (F.apply_zero _)
    · next h => exact e _ _ (spread_mem (le_of_not_ge h))
  · intro t z hz
    change F (mix t 1 (depth z), fun i ↦ mix t (z i) (spread z i)) = q.val z
    rw [depth_one hz, mix_self, e _ _ (mix_mem hz t), r.target, q.property z hz]

private def compressed (p : Ω^ N X x) : Ω^ N X x :=
  ⟨⟨fun z ↦ p (spread z), by fun_prop⟩, fun z hz ↦ by
    have hs := mix_mem hz 1
    simp only [mix_one] at hs
    exact p.property _ hs⟩

omit [Fintype N] [Nonempty N] in
private theorem compressed_homotopic (p : Ω^ N X x) :
    GenLoop.Homotopic p (compressed p) := by
  refine ⟨{
    toFun := fun w ↦ p (fun i ↦ mix w.1 (w.2 i) (spread w.2 i))
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := fun t z hz ↦ (p.property _ (mix_mem hz t)).trans (p.property z hz).symm }⟩
  · intro z
    simp only [mix_zero]
    rfl
  · intro z
    simp only [mix_one]
    rfl

/-- Transport back along the reversed path recovers the based homotopy class. -/
theorem along_symm (p : Ω^ N X x) :
    GenLoop.Homotopic p (along r.symm (along r p)) := by
  refine GenLoop.Homotopic.trans (compressed_homotopic p) ?_
  let F : (compressed p).val.Homotopy (along r p).val :=
    { toFun := fun w ↦ paste r p w.1 w.2
      continuous_toFun := paste_continuous r continuous_const continuous_fst continuous_snd
      map_zero_left := by
        intro z
        change paste r p 0 z = p (spread z)
        unfold paste
        split
        · rfl
        · next h =>
          rw [zero_mul, r.source]
          exact (p.property _ (spread_mem (le_of_not_ge h))).symm
      map_one_left := fun _ ↦ rfl }
  exact along_of_homotopy r.symm F.symm (fun t _ hz ↦ paste_boundary r p (σ t) hz)

/-- Change of base point as a bijection of homotopy classes. -/
def transport (N : Type) [Fintype N] [Nonempty N] :
    HomotopyGroup N X x ≃ HomotopyGroup N X y where
  toFun := Quotient.map (along r) (fun _ _ h ↦ along_homotopic r h)
  invFun := Quotient.map (along r.symm) (fun _ _ h ↦ along_homotopic r.symm h)
  left_inv a := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    exact Quotient.sound (GenLoop.Homotopic.symm (along_symm r p))
  right_inv a := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    have h := along_symm r.symm p
    rw [Path.symm_symm] at h
    exact Quotient.sound (GenLoop.Homotopic.symm h)

end EtaleHomotopy.Higher.Collar
