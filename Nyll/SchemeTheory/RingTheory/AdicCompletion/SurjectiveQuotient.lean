/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import StacksFrontier.RingTheory.Rig.AdicBasic

/-! # Adic completeness of surjective images and local quotients -/

@[expose] public section

universe u v

/-- A surjective image of a Noetherian adically complete ring is complete for the image ideal. -/
theorem IsAdicComplete.map_of_surjective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (I : Ideal R) [IsAdicComplete I R] (f : R →+* S) (hf : Function.Surjective f) :
    IsAdicComplete (I.map f) S := by
  let e : R ⧸ RingHom.ker f ≃+* S := f.quotientKerEquivOfSurjective hf
  have hcomp : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
    RingHom.ext (RingHom.quotientKerEquivOfSurjective_apply_mk hf)
  have hmap : (I.map (Ideal.Quotient.mk (RingHom.ker f))).map e.toRingHom = I.map f := by
    rw [Ideal.map_map, hcomp]
  rw [← hmap]
  exact (IsAdicComplete.congr_ringEquiv _ e).mpr
    (Rig.isAdicComplete_quotient I (RingHom.ker f))

open IsLocalRing in
/-- A local quotient of a complete Noetherian local ring is complete for its own maximal ideal. -/
theorem IsLocalRing.isAdicComplete_maximalIdeal_quotient
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    IsAdicComplete (maximalIdeal (R ⧸ J)) (R ⧸ J) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
  exact Rig.isAdicComplete_quotient (maximalIdeal R) J
