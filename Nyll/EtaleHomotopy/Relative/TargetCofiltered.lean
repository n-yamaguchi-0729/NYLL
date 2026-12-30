/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TargetCones
public import Nyll.EtaleHomotopy.Relative.TargetEqualizer

/-!
# Cofilteredness over a system of targets

For a cofiltered system of targets the category of relative hypercovers
is codirected, and its quotient by homotopies over the target is
cofiltered. The arrows of the indexing category need not be unique.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] {D : I ⥤ SpecialHypercover (x ≫ f)}

namespace RelativeSystem

variable {U V W : RelativeSystem D}

/-- Pull a cospan back to a common index, form a cone there, then project. -/
theorem cone_over (a : U ⟶ W) (b : V ⟶ W) {i : I}
    (p : i ⟶ U.index) (q : i ⟶ V.index) (e : p ≫ a.index = q ≫ b.index) :
    ∃ (R : RelativeSystem D) (r : R ⟶ U) (s : R ⟶ V), r ≫ a = s ≫ b := by
  let d := p ≫ a.index
  let l := factor d (𝟙 i) (U.pullMap p ≫ a) (Category.id_comp d)
  let m := factor d (𝟙 i) (V.pullMap q ≫ b) ((Category.id_comp d).trans e)
  have hl : IsIso l.index := inferInstanceAs (IsIso (𝟙 i))
  have hm : IsIso m.index := inferInstanceAs (IsIso (𝟙 i))
  obtain ⟨R, r, s, h⟩ := cone_overIso l m
  refine ⟨R, r ≫ U.pullMap p, s ≫ V.pullMap q, ?_⟩
  have h' := congrArg (· ≫ W.pullMap d) h
  rw [Category.assoc, Category.assoc] at h' ⊢
  unfold l m at h'
  erw [factor_comp, factor_comp] at h'
  exact h'

variable [IsCofilteredOrEmpty I]

/-- A common predecessor exists for any pair of objects. -/
theorem cone_objs (U V : RelativeSystem D) :
    ∃ (R : RelativeSystem D) (_ : R ⟶ U) (_ : R ⟶ V), True := by
  obtain ⟨i, p, q, _⟩ := IsCofilteredOrEmpty.cone_objs U.index V.index
  let a : U.pull p ⟶ ofIndex D i := (U.pull p).toIndex
  let b : V.pull q ⟶ ofIndex D i := (V.pull q).toIndex
  have ha : IsIso a.index := inferInstanceAs (IsIso (𝟙 i))
  have hb : IsIso b.index := inferInstanceAs (IsIso (𝟙 i))
  obtain ⟨R, r, s, _⟩ := cone_overIso a b
  exact ⟨R, r ≫ U.pullMap p, s ≫ V.pullMap q, trivial⟩

/-- Complete any cospan to a commutative square of relative hypercovers. -/
theorem codirected (a : U ⟶ W) (b : V ⟶ W) :
    ∃ (R : RelativeSystem D) (p : R ⟶ U) (q : R ⟶ V), p ≫ a = q ≫ b := by
  obtain ⟨i, p, q, _⟩ := IsCofilteredOrEmpty.cone_objs U.index V.index
  obtain ⟨j, c, h⟩ := IsCofilteredOrEmpty.cone_maps (p ≫ a.index) (q ≫ b.index)
  apply cone_over a b (c ≫ p) (c ≫ q)
  rw [Category.assoc, Category.assoc, h]

end RelativeSystem

variable (D) [IsCofiltered I]

instance : CategoryTheory.IsConnected (RelativeSystem D) := by
  have : Nonempty (RelativeSystem D) :=
    ⟨RelativeSystem.ofIndex D (IsCofiltered.nonempty (C := I)).some⟩
  refine zigzag_isConnected fun U V => ?_
  obtain ⟨R, r, s, _⟩ := RelativeSystem.cone_objs U V
  exact Zigzag.of_inv_hom r s

namespace RelativeSystemHR

/-- Quotienting by stationary pointed homotopies supplies the remaining equalizers. -/
instance : IsCofiltered (RelativeSystemHR D) where
  nonempty := ⟨(quotient D).obj
    (RelativeSystem.ofIndex D (IsCofiltered.nonempty (C := I)).some)⟩
  cone_objs U V := by
    obtain ⟨R, r, s, _⟩ := RelativeSystem.cone_objs U.as V.as
    exact ⟨(quotient D).obj R, (quotient D).map r, (quotient D).map s, trivial⟩
  cone_maps U V a b := by
    obtain ⟨r, rfl⟩ := exists_map a
    obtain ⟨s, rfl⟩ := exists_map b
    obtain ⟨E, k, h⟩ := RelativeSystem.exists_equalizer r s
    refine ⟨(quotient D).obj E, (quotient D).map k, ?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact CategoryTheory.Quotient.sound _ h

end RelativeSystemHR

end EtaleHomotopy
