/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Change
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gauge

/-!
# Based representations and transport comparison

A comparison which is injective on components gives a bijection on
based representations. Normalize the lifted transport at the base
vertex for surjectivity. For injectivity extend both representations by
trivial transport away from the chosen component and use descent for
the pointed intertwiner.
-/

@[expose] public section

open CategoryTheory Opposite SSet.FundamentalGroupoid
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

open Supported

variable {G : Type v} [Group G] {X Y : SSet.{u}}

private def component (z : X.FundamentalGroupoid) : X.π₀ :=
  SSet.FundamentalGroupoid.rec (motive := fun _ ↦ X.π₀) SSet.π₀.mk z

private theorem component_eq {x y : X.FundamentalGroupoid} (f : x ⟶ y) :
    component x = component y := by
  induction f with
  | homMk e => exact SSet.π₀.sound e
  | inv _ ih => exact ih.symm
  | comp _ _ ih ih' => exact ih.trans ih'

/-- Injectivity on components reflects existence of a path between the chosen vertices. -/
theorem reflect_paths (f : X ⟶ Y) (hf : Function.Injective (SSet.mapπ₀ f))
    (x : X _⦋0⦌) (y : X.FundamentalGroupoid)
    (h : Nonempty (SSet.FundamentalGroupoid.mk (f.app _ x) ≅
      (SSet.mapFundamentalGroupoid f).obj y)) :
    Nonempty (SSet.FundamentalGroupoid.mk x ≅ y) := by
  cases y with
  | mk z =>
    apply nonempty_iso_of_π₀_eq
    exact hf (component_eq h.some.hom)

private theorem supported_gauge (f : X ⟶ Y) (hf : Function.Injective (SSet.mapπ₀ f))
    (x : X _⦋0⦌) (ρ σ : fundamentalGroup (f.app _ x) →* G)
    (e : ρ.comp (mapFundamentalGroup f (x := x) rfl) =
      σ.comp (mapFundamentalGroup f (x := x) rfl)) :
    ((ofMonodromy (extend ρ)).pullback f).Gauge ((ofMonodromy (extend σ)).pullback f) x := by
  rw [gauge_iff, monodromy_pullback, monodromy_pullback, monodromy_ofMonodromy,
    monodromy_ofMonodromy]
  apply exists_natTrans
  · intro γ
    exact (extend_apply ρ (mapFundamentalGroup f rfl γ)).trans
      ((DFunLike.congr_fun e γ).trans (extend_apply σ (mapFundamentalGroup f rfl γ)).symm)
  · intro y z g hy
    have h := mt (reflect_paths f hf x y) hy
    exact (extend_outside ρ ((SSet.mapFundamentalGroupoid f).map g) h).trans
      (extend_outside σ ((SSet.mapFundamentalGroupoid f).map g) h).symm

/-- Extending by trivial transport away from a vertex realizes any representation,
including on disconnected simplicial sets. -/
theorem representation_supported (x : X _⦋0⦌) (ρ : fundamentalGroup x →* G) :
    (ofMonodromy (extend ρ)).representation x = ρ := by
  refine MonoidHom.ext fun γ ↦ ?_
  rw [representation_apply, monodromy_ofMonodromy]
  exact extend_apply ρ γ

/-- The change of frame in a lift can be normalized at any specified vertex. -/
theorem Comparison.pointed_lift {f : X ⟶ Y} (h : Comparison G f)
    (x : X _⦋0⦌) (c : EdgeCocycle G X) : ∃ d, c.Gauge (pullback d f) x := by
  obtain ⟨d, a, ha⟩ := h.lift c
  let b : Y _⦋0⦌ → G := fun _ ↦ (a x)⁻¹
  exact ⟨d.change b, _, inv_mul_cancel (a x), ha.trans ((d.intertwines_change b).pullback f)⟩

/-- A comparison injective on components induces a bijection on based representations. -/
theorem Comparison.bijective_precomp {f : X ⟶ Y} (h : Comparison G f)
    (hf : Function.Injective (SSet.mapπ₀ f)) {x : X _⦋0⦌} {y : Y _⦋0⦌} (e : f.app _ x = y) :
    Function.Bijective (fun ρ : fundamentalGroup y →* G ↦ ρ.comp (mapFundamentalGroup f e)) := by
  subst y
  constructor
  · intro ρ σ he
    obtain ⟨a, ea, ha⟩ := supported_gauge f hf x ρ σ he
    obtain ⟨b, ⟨hb, eb⟩, -⟩ := h.descend (ofMonodromy (extend ρ)) (ofMonodromy (extend σ)) a ha
    have hr := representation_eq _ _ (f.app _ x) ⟨b, (congrFun eb x).trans ea, hb⟩
    rwa [representation_supported, representation_supported] at hr
  · intro ρ
    obtain ⟨d, hd⟩ := h.pointed_lift x (ofMonodromy (extend ρ))
    refine ⟨d.representation (f.app _ x), ?_⟩
    exact (d.representation_pullback f rfl).symm.trans
      ((representation_eq _ _ _ hd).symm.trans (representation_supported x ρ))

end EtaleHomotopy.EdgeCocycle
