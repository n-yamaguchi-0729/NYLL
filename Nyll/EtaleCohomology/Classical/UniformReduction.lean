/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicProjection
import Nyll.EtaleCohomology.Classical.BoundedProjection
import Nyll.EtaleCohomology.Classical.ConstantConnecting

/-!
# Uniform lifting of multiples of finite-level cohomology classes

An endomorphism of a finite cyclic group is given by an integer. Thus
every inclusion supplied by the coefficient sequence carries a liftable
class to a liftable class, without choosing a generator of the kernel.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace EtaleCohomology.Classical

attribute [local instance] constantSheaf_preservesFiniteLimits

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

private theorem scalar_cyclic_endomorphism (n : ℕ) [NeZero n]
    (f : AddCommGrpCat.of (ULift.{u} (ZMod n)) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod n))) :
    ∃ k : ℕ, f = k • 𝟙 _ := by
  let a := ULift.up.{u} (1 : ZMod n)
  have h (x : ULift.{u} (ZMod n)) : x.down.val • a = x := by
    apply ULift.ext
    change x.down.val • (1 : ZMod n) = x.down
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  refine ⟨(f a).down.val, ?_⟩
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change f x = (f a).down.val • x
  conv_lhs => rw [← h x, map_nsmul, ← h (f a), smul_comm, h]

omit [Fact ℓ.Prime] in
private theorem truncation_zero_id :
    ellPowerTruncation.{u} ℓ (Nat.zero_le 0) = 𝟙 _ := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  apply ULift.ext
  exact map_intCast (ZMod.castHom (dvd_refl _) _) z

omit [Fact ℓ.Prime] in
private theorem truncation_zero_step (r : ℕ) :
    ellPowerTruncation.{u} ℓ (Nat.le_succ r) ≫ ellPowerTruncation ℓ (Nat.zero_le r) =
      ellPowerTruncation ℓ (Nat.zero_le (r + 1)) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  apply ULift.ext
  change ZMod.castHom _ _ (ZMod.castHom _ _ (z : ZMod (ℓ ^ (r + 1 + 1)))) =
    ZMod.castHom _ (ZMod (ℓ ^ (0 + 1))) (z : ZMod (ℓ ^ (r + 1 + 1)))
  rw [map_intCast, map_intCast, map_intCast]

/-- One common power of the prime kills the cokernel of every projection
from the integral group. Finiteness is required only modulo the prime. -/
theorem exists_uniform_ellAdicProjection_multiple (h : Finite (finiteLevelCohomology X ℓ 0 i)) :
    ∃ a : ℕ, ∀ r (x : finiteLevelCohomology X ℓ r i),
      ∃ z : ellAdicCohomology X ℓ i, ellAdicProjection X ℓ i r z = ℓ ^ a • x := by
  have : ∀ r, Finite (finiteLevelCohomology X ℓ r i) :=
    finite_finiteLevelCohomology_of_mod X ℓ i h
  let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let G := F ⋙ Sheaf.functorH X.smallEtaleTopology i
  let q : ∀ r, finiteLevelCohomology X ℓ r i →+ finiteLevelCohomology X ℓ 0 i :=
    fun r => (G.map (ellPowerTruncation ℓ (Nat.zero_le r))).hom
  refine exists_uniform_projection_multiple (A := fun r => finiteLevelCohomology X ℓ r i)
    (p := fun r => finiteLevelReduction X ℓ r i) ℓ q ?_ ?_ ?_
    (finiteLevelCohomology_nsmul_eq_zero X ℓ i)
  · dsimp only [q]
    rw [truncation_zero_id, G.map_id]
    rfl
  · intro r x
    have e := congrArg (fun a => G.map a) (truncation_zero_step.{u} ℓ r)
    rw [G.map_comp] at e
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x
  · intro r x hx
    obtain ⟨j, w, hs, _⟩ := ellPowerTruncation_shortExact.{u} (Fact.out : ℓ.Prime).pos
      (Nat.zero_le (r + 1)) (Nat.le_succ r) (by omega)
    obtain ⟨k, hk⟩ := scalar_cyclic_endomorphism _
      (ellPowerTruncation ℓ (Nat.le_succ r) ≫ j)
    refine ⟨(G.map j).hom, k, ?_, Sheaf.H.longSequence_exact₂ (hs.map_of_exact F) x hx⟩
    intro z
    have e := congrArg (fun a => G.map a) hk
    rw [G.map_comp, G.map_nsmul, G.map_id] at e
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) z

end EtaleCohomology.Classical
