/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.SmoothPencil
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition

/-!
# Restricting a pencil to its graph

Replace the open in the marked fibre by the inverse image of the smooth
graph in the ambient variety. This is a Cartesian construction on the
member and the ambient open. In particular it makes sense with descent
data for just these two schemes and the closed complement.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] {X Y V : Scheme.{u}} {p : X ⟶ Spec (.of K)}
    {j : Y ⟶ X} {Z : Set X} (F : SmoothPencil p j Z)
    (U : X.Opens) (hu : Set.range U.ι.base = Set.range (F.v ≫ F.i).base)

include hu in
/-- On the inverse image of the graph, the pencil map of the member
factors through the open of the ambient variety. -/
theorem exists_pencil_graph_factor :
    ∃ e : U.toScheme ⟶ F.P, e ≫ F.i = U.ι ∧
      pullback.fst j U.ι ≫ F.e = pullback.snd j U.ι ≫ e := by
  have := F.open_ambient
  let b := IsOpenImmersion.lift (F.v ≫ F.i) U.ι hu.le
  have hb : b ≫ F.v ≫ F.i = U.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨b ≫ F.v, by rw [Category.assoc, hb], ?_⟩
  have h : Set.range (pullback.fst j U.ι).base ⊆ j.base ⁻¹' Zᶜ := by
    rintro _ ⟨x, rfl⟩
    change j (pullback.fst j U.ι x) ∈ Zᶜ
    rw [← Scheme.Hom.comp_apply, pullback.condition]
    have hx : (pullback.snd j U.ι ≫ U.ι) x ∈ Set.range (F.v ≫ F.i).base := by
      rw [← hu]
      exact ⟨pullback.snd j U.ι x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact F.graph.subset (show F.v y ∈ Set.range F.v.base from ⟨y, rfl⟩)
  obtain ⟨a, ha, hj⟩ := F.exists_lift_off_axis (pullback.fst j U.ι) h
  have hab : a = pullback.snd j U.ι ≫ b := by
    apply (cancel_mono (F.v ≫ F.i)).mp
    rw [← hj, pullback.condition, Category.assoc, hb]
  rw [ha, hab, Category.assoc]

include hu in
/-- The supported classes on the new complement in the marked fibre
already vanish on the original open away from the axis. -/
theorem ker_graph_pullback_le {ℓ : ℕ} [Fact ℓ.Prime] (v : V ⟶ Y) (a : V ⟶ F.W)
    (ha : v ≫ F.e = a ≫ F.v) (m : ℕ) :
    LinearMap.ker (rationalEllAdicCohomologyPullback ℓ (pullback.fst j U.ι) m) ≤
      LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) := by
  have hj : v ≫ j = a ≫ F.v ≫ F.i := by
    refine (congrArg (fun h => v ≫ h) F.member.symm).trans ?_
    rw [← Category.assoc, ha, Category.assoc]
  have hr : Set.range (v ≫ j).base ⊆ Set.range U.ι.base := by
    rw [hu, hj]
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, rfl⟩
  let b := IsOpenImmersion.lift U.ι (v ≫ j) hr
  have hb : v ≫ j = b ≫ U.ι := (IsOpenImmersion.lift_fac _ _ _).symm
  let c := pullback.lift v b hb
  have hc : c ≫ pullback.fst j U.ι = v := pullback.lift_fst _ _ _
  intro y hy
  rw [LinearMap.mem_ker] at hy ⊢
  rw [← hc, rationalEllAdicCohomologyPullback_comp, LinearMap.comp_apply, hy, map_zero]

end EtaleCohomology.Lefschetz
