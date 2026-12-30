/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.InvariantPointDescent
public import Nyll.SchemeTheory.FiniteEtale.Algebra.FiniteGeometricallyReducedEtale
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Invariant labels on nonreduced finite schemes over perfect fields

The geometric points detect maps to finite constant schemes even in
positive characteristic. First descend through the finite étale reduced
quotient. Existence and uniqueness of the lift through the nilradical
use formal smoothness and formal unramifiedness of the constant scheme.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory.InvariantPointDescent

universe u

variable {k Ω A : Type u} [Field k] [PerfectField k] [Field Ω] [Algebra k Ω]
variable [CommRing A] [Algebra k A] [Module.Finite k A]

omit [PerfectField k] in
private theorem nilpotent_ker_reduction :
    IsNilpotent (RingHom.ker (Ideal.Quotient.mkₐ k (nilradical A)).toRingHom) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  change IsNilpotent (RingHom.ker (Ideal.Quotient.mk (nilradical A)))
  rw [Ideal.mk_ker]
  exact IsArtinianRing.isNilpotent_nilradical A

private theorem etale_reduction : Algebra.Etale k (A ⧸ nilradical A) := by
  have : IsReduced (A ⧸ nilradical A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have : Module.Finite k (A ⧸ nilradical A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (nilradical A)).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k (nilradical A))
  exact Algebra.etale_of_finite_of_isReduced_of_perfectField _ _

variable [IsSepClosed Ω]

/-- A map to a formally unramified target from a finite scheme over a
perfect field is determined by its geometric points. -/
theorem algHom_ext_of_geometric_evaluations {B : Type u} [CommRing B] [Algebra k B]
    [Algebra.FormallyUnramified k B] {f g : B →ₐ[k] A}
    (h : ∀ (b : B) (x : A →ₐ[k] Ω), x (f b) = x (g b)) : f = g := by
  let q := Ideal.Quotient.mkₐ k (nilradical A)
  have : Algebra.Etale k (A ⧸ nilradical A) := etale_reduction
  apply Algebra.FormallyUnramified.lift_unique' q (nilpotent_ker_reduction (k := k) (A := A))
  apply AlgHom.ext
  intro b
  apply ext_of_point_evaluations (k := k) (Ω := Ω) (A := A ⧸ nilradical A)
  intro x
  exact h b (x.comp q)

/-- A Galois-invariant function on geometric points of any finite scheme
over a perfect field is induced by an actual map to the constant scheme. -/
theorem exists_constantPullback_of_invariant [IsGalois k Ω] {G : Type u} [Finite G]
    (f : (A →ₐ[k] Ω) → G)
    (hf : ∀ (σ : Ω ≃ₐ[k] Ω) (x : A →ₐ[k] Ω), f (σ.toAlgHom.comp x) = f x) :
    ∃ g : (G → k) →ₐ[k] A, ∀ (a : G → k) (x : A →ₐ[k] Ω),
      x (g a) = algebraMap k Ω (a (f x)) := by
  let : Fintype G := Fintype.ofFinite G
  let q := Ideal.Quotient.mkₐ k (nilradical A)
  have hs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k (nilradical A)
  have : Module.Finite k (A ⧸ nilradical A) := Module.Finite.of_surjective q.toLinearMap hs
  have : Algebra.Etale k (A ⧸ nilradical A) := etale_reduction
  obtain ⟨g, hg⟩ := exists_pullback_of_invariant
    (fun x : (A ⧸ nilradical A) →ₐ[k] Ω => f (x.comp q))
    (fun σ x => hf σ (x.comp q))
  have hn := nilpotent_ker_reduction (k := k) (A := A)
  let s := Algebra.FormallySmooth.liftOfSurjective g q hs hn
  refine ⟨s, ?_⟩
  intro a x
  have hx (t : A) (ht : t ∈ nilradical A) : x t = 0 :=
    ((mem_nilradical.mp ht).map x).eq_zero
  let y := Ideal.Quotient.liftₐ (nilradical A) x hx
  have he : y.comp q = x := Ideal.Quotient.liftₐ_comp _ _ _
  have hsq : q (s a) = g a := Algebra.FormallySmooth.liftOfSurjective_apply g q hs hn a
  calc
    x (s a) = y (q (s a)) := (AlgHom.congr_fun he (s a)).symm
    _ = algebraMap k Ω (a (f (y.comp q))) := (congrArg y hsq).trans (hg a y)
    _ = algebraMap k Ω (a (f x)) := by rw [he]

end SchemeTheory.InvariantPointDescent
