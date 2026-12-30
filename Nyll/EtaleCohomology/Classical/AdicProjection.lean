/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.EllPowerSequence
import Nyll.EtaleCohomology.Classical.ConstantConnecting
import Nyll.EtaleCohomology.Classical.SequentialExact
import Mathlib.GroupTheory.Index

/-!
# Kernels of projections from classical integral cohomology

Finiteness modulo ℓ implies finiteness at each level. If a compatible
family vanishes at level `a`, truncate it from level `a + b + 1` to
level `b`. Exactness then exhibits the truncated class as a multiple
of `ℓ^(a+1)`. The finite systems of possible divisors have a section.
Surjectivity of the cohomological transition maps is never required.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace EtaleCohomology.Classical

attribute [local instance] constantSheaf_preservesFiniteLimits

variable (X : Scheme.{u}) (ℓ : ℕ) (i : ℕ)

/-- The coefficient exponent annihilates the actual finite-level group. -/
theorem finiteLevelCohomology_nsmul_eq_zero (n : ℕ) (x : finiteLevelCohomology X ℓ n i) :
    ℓ ^ (n + 1) • x = 0 := by
  let A := ellPowerCoefficients.{u} ℓ n
  let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    Sheaf.functorH X.smallEtaleTopology i
  have h : ℓ ^ (n + 1) • 𝟙 A = 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply ULift.ext
    change ℓ ^ (n + 1) • a.down = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg (fun f : A ⟶ A => F.map f) h
  rw [F.map_nsmul, F.map_id, F.map_zero] at he
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) x

private theorem ellPowerTruncation_self (a : ℕ) :
    ellPowerTruncation.{u} ℓ (le_refl a) = 𝟙 _ := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  apply ULift.ext
  exact map_intCast (ZMod.castHom (dvd_refl _) _) z

private theorem ellPowerTruncation_succ {a b : ℕ} (h : a ≤ b) :
    ellPowerTruncation.{u} ℓ (Nat.le_succ b) ≫ ellPowerTruncation ℓ h =
      ellPowerTruncation ℓ (Nat.le.step h) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  apply ULift.ext
  change ZMod.castHom _ _ (ZMod.castHom _ _ (z : ZMod (ℓ ^ (b + 1 + 1)))) =
    ZMod.castHom _ (ZMod (ℓ ^ (a + 1))) (z : ZMod (ℓ ^ (b + 1 + 1)))
  rw [map_intCast, map_intCast, map_intCast]

variable [Fact ℓ.Prime]

/-- Finiteness at level zero propagates by the long exact sequence. -/
theorem finite_finiteLevelCohomology_of_mod (h : Finite (finiteLevelCohomology X ℓ 0 i))
    (r : ℕ) : Finite (finiteLevelCohomology X ℓ r i) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨j, w, hs⟩ := ellPowerReduction_shortExact.{u} (Fact.out : ℓ.Prime).pos r
    let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
    let f := Sheaf.H.map (F.map j) i
    let g := finiteLevelReduction X ℓ r i
    have hf : Finite (Sheaf.H.{u} (F.obj (ellPowerCoefficients ℓ 0)) i) := h
    refine g.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
    apply Set.finite_coe_iff.mpr
    apply (Set.finite_range f).subset
    intro x hx
    exact Sheaf.H.longSequence_exact₂ (hs.map_of_exact F) x hx

private theorem truncate_family (x : ellAdicCohomology X ℓ i) {a b : ℕ} (h : a ≤ b) :
    Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (ellPowerTruncation ℓ h)) i (x.val b) = x.val a := by
  let G := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    Sheaf.functorH X.smallEtaleTopology i
  change G.map (ellPowerTruncation ℓ h) (x.val b) = x.val a
  induction h with
  | refl =>
    rw [ellPowerTruncation_self, G.map_id]
    rfl
  | @step b h ih =>
    rw [← ellPowerTruncation_succ ℓ h, G.map_comp]
    exact (congrArg (fun z => G.map (ellPowerTruncation ℓ h) z) (x.property b)).trans ih

private theorem divisible_at_level (x : ellAdicCohomology X ℓ i) {a : ℕ} (hx : x.val a = 0)
    (b : ℕ) : ∃ y : finiteLevelCohomology X ℓ b i, ℓ ^ (a + 1) • y = x.val b := by
  let c := a + b + 1
  have h : a ≤ c := by dsimp [c]; omega
  have k : b ≤ c := by dsimp [c]; omega
  obtain ⟨j, w, hs, hj⟩ := ellPowerTruncation_shortExact.{u} (Fact.out : ℓ.Prime).pos h k
    (by dsimp [c]; omega)
  let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let G := F ⋙ Sheaf.functorH X.smallEtaleTopology i
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₂ (hs.map_of_exact F) (x.val c)
    ((truncate_family X ℓ i x h).trans hx)
  refine ⟨y, ?_⟩
  have hb := truncate_family X ℓ i x k
  change G.map (ellPowerTruncation ℓ k) (x.val c) = x.val b at hb
  change G.map j y = x.val c at hy
  rw [← hy] at hb
  change (G.map j ≫ G.map (ellPowerTruncation ℓ k)) y = x.val b at hb
  rw [← G.map_comp, hj, G.map_nsmul, G.map_id] at hb
  exact hb

private theorem nsmul_lift {A : ℕ → Type u} [∀ r, AddCommGroup (A r)]
    [∀ r, Finite (A r)] (p : ∀ r, A (r + 1) →+ A r) (n : ℕ)
    (x : sequentialLimit A p) (h : ∀ r, ∃ y : A r, n • y = x.val r) :
    ∃ y : sequentialLimit A p, n • y = x := by
  let f : ∀ r, A r →+ A r := fun r => n • AddMonoidHom.id (A r)
  have hf (r : ℕ) (z : A (r + 1)) : f r (p r z) = p r (f (r + 1) z) := by
    change n • p r z = p r (n • z)
    rw [map_nsmul]
  obtain ⟨y, hy⟩ := (mem_range_sequentialLimitMap_iff
    (A := A) (B := A) (p := p) (q := p) f hf x).mpr h
  exact ⟨y, hy⟩

/-- The kernel of projection to level `a` consists precisely of multiples
of `ℓ^(a+1)`. This includes cohomology groups with torsion. -/
theorem ellAdicProjection_eq_zero_iff (h : Finite (finiteLevelCohomology X ℓ 0 i))
    (a : ℕ) (x : ellAdicCohomology X ℓ i) :
    ellAdicProjection X ℓ i a x = 0 ↔ ∃ y : ellAdicCohomology X ℓ i, ℓ ^ (a + 1) • y = x := by
  constructor
  · intro hx
    have : ∀ r, Finite (finiteLevelCohomology X ℓ r i) :=
      finite_finiteLevelCohomology_of_mod X ℓ i h
    exact nsmul_lift (A := fun r => finiteLevelCohomology X ℓ r i)
      (fun r => finiteLevelReduction X ℓ r i) _ x (divisible_at_level X ℓ i x (a := a) hx)
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    exact finiteLevelCohomology_nsmul_eq_zero X ℓ i a _

end EtaleCohomology.Classical
