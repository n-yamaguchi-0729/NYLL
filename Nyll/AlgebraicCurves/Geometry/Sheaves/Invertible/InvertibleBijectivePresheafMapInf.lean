/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.BijectivePresheafMapInf
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization

/-! # Hartogs extension for line bundles in local coordinates -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

variable {X : Scheme.{u}} {L : X.Modules}

private noncomputable abbrev cut {V W : X.Opens} (h : W ≤ V) (t : Γ(L, V)) : Γ(L, W) :=
  L.presheaf.map (homOfLE h).op t

private theorem nested {A B C : X.Opens} (h : B ≤ A) (k : C ≤ B) (t : Γ(L, A)) :
    cut k (cut h t) = cut (k.trans h) t :=
  (PresheafOfModules.map_comp_apply L.val (homOfLE h).op (homOfLE k).op t).symm

private theorem extendFromCharts (V U : X.Opens) (D : X → X.Opens)
    (sub : ∀ x, D x ≤ V) (cover : ∀ x, x ∈ V → x ∈ D x)
    (charts : ∀ x W, W ≤ D x →
      Function.Bijective (cut (L := L) (inf_le_left : W ⊓ U ≤ W))) :
    Function.Bijective (cut (L := L) (inf_le_left : V ⊓ U ≤ V)) := by
  let F : TopCat.Sheaf Ab X.carrier := ⟨L.presheaf, L.isSheaf⟩
  have total : V ≤ ⨆ x, D x := fun x hx => Opens.mem_iSup.mpr ⟨x, cover x hx⟩
  have square {A B : X.Opens} (h : B ≤ A) (t : Γ(L, A)) :
      cut (inf_le_left : B ⊓ U ≤ B) (cut h t) =
        cut (inf_le_inf_right U h) (cut inf_le_left t) :=
    (nested h inf_le_left t).trans (nested inf_le_left (inf_le_inf_right U h) t).symm
  constructor
  · intro a b hab
    apply F.eq_of_locally_eq' D V (fun x => homOfLE (sub x)) total
    intro x
    apply (charts x _ le_rfl).1
    change cut _ (cut (sub x) a) = cut _ (cut (sub x) b)
    rw [square, square, hab]
  · intro t
    choose lift spec using fun x =>
      (charts x _ le_rfl).2 (cut (inf_le_inf_right U (sub x)) t)
    have overlap (x : X) {W : X.Opens} (i : W ≤ D x) :
        cut (inf_le_left : W ⊓ U ≤ W) (cut i (lift x)) =
          cut (inf_le_inf_right U (i.trans (sub x))) t := by
      rw [square, spec, nested]
    have compatible : TopCat.Presheaf.IsCompatible L.presheaf D lift := by
      intro x y
      apply (charts x (D x ⊓ D y) inf_le_left).1
      exact (overlap x inf_le_left).trans (overlap y inf_le_right).symm
    obtain ⟨s, hs, _⟩ := F.existsUnique_gluing' D V (fun x => homOfLE (sub x)) total lift compatible
    refine ⟨s, ?_⟩
    have total' : V ⊓ U ≤ ⨆ x, D x ⊓ U :=
      fun x hx => Opens.mem_iSup.mpr ⟨x, cover x hx.1, hx.2⟩
    apply F.eq_of_locally_eq' (fun x => D x ⊓ U) (V ⊓ U)
      (fun x => homOfLE (inf_le_inf_right U (sub x))) total'
    intro x
    exact (square (sub x) s).symm.trans
      ((congrArg (cut (L := L) (inf_le_left : D x ⊓ U ≤ D x)) (hs x)).trans (spec x))

theorem bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X] (V U : X.Opens)
    (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Function.Bijective (L.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  have frames (x : X) : ∃ (O : X.Opens) (s : Γ(L, O)), x ∈ O ∧ IsFrameOn s O := by
    obtain ⟨O, hx, ⟨e⟩⟩ := hL.exists_trivialization x
    obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit O e
    exact ⟨O, s, hx, hs⟩
  choose O s inside frame using frames
  refine extendFromCharts V U (fun x => V ⊓ O x) (fun _ => inf_le_left)
    (fun x hx => ⟨hx, inside x⟩) ?_
  intro x W hw
  have i : W ≤ O x := hw.trans inf_le_right
  have j : W ≤ V := hw.trans inf_le_left
  have scalar := Scheme.bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk W U
    (fun y hy => hV y (j hy)) (fun y hy => hU y (j hy))
  let r : W ⊓ U ≤ W := inf_le_left
  apply (Function.Bijective.of_comp_iff _ ((frame x).bijective i i)).mp
  have commute :
      cut (L := L) r ∘ (fun a : Γ(X, W) => a • cut i (s x)) =
      (fun a : Γ(X, W ⊓ U) => a • cut (r.trans i) (s x)) ∘ X.presheaf.map (homOfLE r).op := by
    funext a
    simp only [Function.comp_apply]
    rw [← nested i r (s x)]
    simp only [cut, Scheme.Modules.map_smul]
  rw [commute]
  exact ((frame x).bijective (r.trans i) (r.trans i)).comp scalar

end AlgebraicGeometry.Scheme.Modules.IsInvertible
