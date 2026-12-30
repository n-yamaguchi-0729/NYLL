/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.MarkedPlaneCancellation
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerRegularLifting
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRepresentationCancellation
import Mathlib.Algebra.Module.Submodule.Range

/-! # The same marked-plane splitting over a commutative coefficient ring -/

public section

namespace Representation

open scoped MonoidAlgebra

universe u v w

/-- The marked trivial and scalar generators split off with their evaluation
coordinates and the original pairing on the orthogonal complement. -/
theorem exists_integralMarkedPlaneProdEquiv {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [AddCommGroup H] [Module k H]
    (ρ : Representation k G H) (η : Representation k G k)
    (χ : G → kˣ) (hη : ∀ g z, η g z = (χ g : k) * z)
    (b : H →ₗ[k] H →ₗ[k] k) (ν w : H) (ha : ∀ x, b x x = 0) (hων : b w ν = 1)
    (hν : ∀ g, ρ g ν = ν) (hw : ∀ g, ρ g w = (χ g : k) • w)
    (S : Subrepresentation ρ) (hS : S.toSubmodule = (b w).ker ⊓ (b.flip ν).ker) :
    ∃ e : (((trivial k G k).prod η).prod S.toRepresentation).Equiv ρ,
      (∀ x, e x = x.1.1 • ν + x.1.2 • w + x.2.val) ∧
      ∀ x y, b (e x) (e y) =
        x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2.val y.2.val :=
  exists_markedPlaneProdEquiv ρ η χ hη b ν w ha hων hν hw S hS

/-- Reducing the same integral plane chart identifies its actual residual
complement. Cancellation of the two residual lines and lifting their regular
generators give a regular basis of the original integral complement. The actual
image, reduction, plane chart and matching regular generators are retained. -/
theorem nonempty_primePowerRegularComplement_of_reduction
    (p s n : ℕ) [NeZero p] (hs : 0 < s)
    {G H M V : Type v} [Group G] [Finite G]
    [AddCommGroup H] [Module (ZMod (p ^ s)) H]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (ρ : Representation (ZMod (p ^ s)) G H) (ρp : Representation (ZMod p) G V)
    (σ : Representation (ZMod (p ^ s)) G M)
    (plane : Representation (ZMod (p ^ s)) G (ZMod (p ^ s) × ZMod (p ^ s)))
    (planep : Representation (ZMod p) G (ZMod p × ZMod p))
    (e : (plane.prod σ).Equiv ρ)
    (r : H →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (hr : Function.Surjective r)
    (hKer : ∀ x : H, r x = 0 → ∃ y : H, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = ρp g (r x))
    (hPlane : ∀ g x,
      (ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (plane g x).1,
        ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (plane g x).2) =
      planep g (ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) x.1,
        ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) x.2))
    (ep : ρp.Equiv (planep.prod (free (ZMod p) G (Fin n))))
    (hCard : Nat.card H = (p ^ s) ^ (n * Nat.card G + 2)) :
    ∃ (eFree : (free (ZMod (p ^ s)) G (Fin n)).Equiv σ)
      (Sp : Subrepresentation ρp)
      (rS : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] Sp.toSubmodule)
      (eReduced : (planep.prod Sp.toRepresentation).Equiv ρp)
      (eResidual : Sp.toRepresentation.Equiv (free (ZMod p) G (Fin n))),
      (∀ v : V, v ∈ Sp.toSubmodule ↔ ∃ x : M, r (e ((0, 0), x)) = v) ∧
      (∀ x : M, (rS x : V) = r (e ((0, 0), x))) ∧
      Function.Surjective rS ∧
      (∀ x : M, rS x = 0 ↔ ∃ y : M, p • y = x) ∧
      (∀ g x, rS (σ g x) = Sp.toRepresentation g (rS x)) ∧
      (∀ x : (ZMod p × ZMod p) × Sp.toSubmodule,
        eReduced x = x.1.1 • r (e ((1, 0), 0)) +
          x.1.2 • r (e ((0, 1), 0)) + x.2.val) ∧
      (∀ x : (ZMod (p ^ s) × ZMod (p ^ s)) × M,
        eReduced ((ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) x.1.1,
          ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) x.1.2), rS x.2) = r (e x)) ∧
      ∀ i : Fin n, rS (eFree (Finsupp.single i (.single 1 1))) =
        eResidual.symm (Finsupp.single i (.single 1 1)) := by
  classical
  let R := ZMod (p ^ s)
  let k := ZMod p
  let red : R →+* k := ZMod.castHom (dvd_pow_self p hs.ne') k
  let : RingHomSurjective red := ⟨ZMod.castHom_surjective (dvd_pow_self p hs.ne')⟩
  let i : σ.IntertwiningMap ρ :=
    e.toIntertwiningMap.comp (IntertwiningMap.inr R plane σ)
  let rM : M →ₛₗ[red] V := r.comp i.toLinearMap
  have hrM (g : G) (x : M) : rM (σ g x) = ρp g (rM x) := by
    change r (i (σ g x)) = ρp g (r (i x))
    rw [i.isIntertwining, hAction]
  let Sp : Subrepresentation ρp :=
    ⟨LinearMap.range rM, fun g _ hx => by
      obtain ⟨x, rfl⟩ := hx
      exact ⟨σ g x, hrM g x⟩⟩
  let rS : M →ₛₗ[red] Sp.toSubmodule := rM.rangeRestrict
  have hrS : Function.Surjective rS := rM.surjective_rangeRestrict
  have hKerS (x : M) (hx : rS x = 0) : ∃ y : M, p • y = x := by
    have hx' : r (e ((0, 0), x)) = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := hKer _ hx'
    refine ⟨(e.symm y).2, ?_⟩
    have h := congrArg (fun z : H => (e.symm z).2) hy
    rw [map_nsmul, e.symm_apply_apply] at h
    exact h
  have hActionS (g : G) (x : M) :
      rS (σ g x) = Sp.toRepresentation g (rS x) := by
    apply Subtype.ext
    exact hrM g x
  let ν : H := e ((1, 0), 0)
  let w : H := e ((0, 1), 0)
  let fν : k →ₗ[k] V := (LinearMap.id : k →ₗ[k] k).smulRight (r ν)
  let fw : k →ₗ[k] V := (LinearMap.id : k →ₗ[k] k).smulRight (r w)
  let f : (k × k) × Sp.toSubmodule →ₗ[k] V :=
    (fν.coprod fw).coprod Sp.toSubmodule.subtype
  let rD : (R × R) × M → (k × k) × Sp.toSubmodule :=
    fun x => ((red x.1.1, red x.1.2), rS x.2)
  have hCoords (x : (R × R) × M) :
      e x = x.1.1 • ν + x.1.2 • w + i x.2 := by
    have hx : x = x.1.1 • (((1, 0), 0) : (R × R) × M) +
        x.1.2 • ((0, 1), 0) + ((0, 0), x.2) := by
      apply Prod.ext
      · apply Prod.ext
        · change x.1.1 = x.1.1 * 1 + x.1.2 * 0 + 0
          ring
        · change x.1.2 = x.1.1 * 0 + x.1.2 * 1 + 0
          ring
      · change x.2 = x.1.1 • (0 : M) + x.1.2 • 0 + x.2
        rw [smul_zero, smul_zero, zero_add, zero_add]
    calc
      e x = e (x.1.1 • (((1, 0), 0) : (R × R) × M) +
          x.1.2 • ((0, 1), 0) + ((0, 0), x.2)) := congrArg e hx
      _ = x.1.1 • ν + x.1.2 • w + i x.2 := by
        rw [map_add, map_add, map_smul, map_smul]
        rfl
  have hFormula (x : (R × R) × M) : f (rD x) = r (e x) := by
    change red x.1.1 • r ν + red x.1.2 • r w + r (i x.2) = r (e x)
    rw [hCoords, map_add, map_add, r.map_smulₛₗ, r.map_smulₛₗ]
  have hrD : Function.Surjective rD := by
    rintro ⟨⟨a, b⟩, x⟩
    obtain ⟨a', ha⟩ := red.surjective a
    obtain ⟨b', hb⟩ := red.surjective b
    obtain ⟨x', hx⟩ := hrS x
    exact ⟨((a', b'), x'), Prod.ext (Prod.ext ha hb) hx⟩
  have hRedP (a : R) : red (p • a) = 0 := by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hfInjective : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    obtain ⟨x, hx⟩ := hrD z
    have hz' : r (e x) = 0 := (hFormula x).symm.trans ((congrArg f hx).trans hz)
    obtain ⟨y, hy⟩ := hKer _ hz'
    have hxy : p • e.symm y = x := by
      have h : e.toLinearEquiv.symm (p • y) = e.toLinearEquiv.symm (e x) :=
        congrArg e.toLinearEquiv.symm hy
      exact (map_nsmul e.toLinearEquiv.symm p y).symm.trans
        (h.trans (e.toLinearEquiv.symm_apply_apply x))
    have hx0 : rD x = 0 := by
      rw [← hxy]
      apply Prod.ext
      · apply Prod.ext
        · exact hRedP (e.symm y).1.1
        · exact hRedP (e.symm y).1.2
      · change rS (p • (e.symm y).2) = 0
        rw [map_nsmul]
        exact ZModModule.char_nsmul_eq_zero (n := p) (rS (e.symm y).2)
    exact hx.symm.trans hx0
  have hfSurjective : Function.Surjective f := by
    intro v
    obtain ⟨x, hx⟩ := hr v
    refine ⟨rD (e.symm x), ?_⟩
    rw [hFormula, e.apply_symm_apply, hx]
  have hDAction (g : G) (x : (R × R) × M) :
      rD ((plane.prod σ) g x) = (planep.prod Sp.toRepresentation) g (rD x) :=
    Prod.ext (hPlane g x.1) (hActionS g x.2)
  let eReduced : (planep.prod Sp.toRepresentation).Equiv ρp :=
    Representation.Equiv.mk (LinearEquiv.ofBijective f ⟨hfInjective, hfSurjective⟩)
      fun g => LinearMap.ext fun z => by
        obtain ⟨x, rfl⟩ := hrD z
        change f ((planep.prod Sp.toRepresentation) g (rD x)) = ρp g (f (rD x))
        rw [← hDAction, hFormula]
        have he : e ((plane.prod σ) g x) = ρ g (e x) :=
          DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
        exact (congrArg r he).trans ((hAction g (e x)).trans
          (congrArg (ρp g) (hFormula x).symm))
  let : Finite Sp.toSubmodule := Finite.of_injective Subtype.val Subtype.coe_injective
  let a : k[G] ≃ₗ[k] (G → k) := (MonoidAlgebra.coeffLinearEquiv k).trans
    (Finsupp.linearEquivFunOnFinite k k G)
  let d : (Fin n →₀ k[G]) ≃ₗ[k] (Fin n → k[G]) :=
    Finsupp.linearEquivFunOnFinite k k[G] (Fin n)
  let : Finite k[G] := Finite.of_equiv (G → k) a.symm.toEquiv
  let : Finite (Fin n →₀ k[G]) := Finite.of_equiv (Fin n → k[G]) d.symm.toEquiv
  obtain ⟨eResidual⟩ := nonempty_equiv_of_prod_left (eReduced.trans ep)
  let v : Fin n → Sp.toSubmodule :=
    freeLiftLEquiv Sp.toRepresentation (Fin n) eResidual.symm.toIntertwiningMap
  have hv : Function.Surjective (freeLift Sp.toRepresentation v) := by
    have hLift : freeLift Sp.toRepresentation v = eResidual.symm.toIntertwiningMap :=
      (freeLiftLEquiv Sp.toRepresentation (Fin n)).symm_apply_apply
        eResidual.symm.toIntertwiningMap
    rw [hLift]
    exact eResidual.symm.toLinearEquiv.surjective
  have hCardM : Nat.card M = (p ^ s) ^ (n * Nat.card G) := by
    have h := Nat.card_congr e.toLinearEquiv.toEquiv
    simp only [Nat.card_prod, Nat.card_zmod, hCard] at h
    have h' : (p ^ s * p ^ s) * Nat.card M =
        (p ^ s * p ^ s) * (p ^ s) ^ (n * Nat.card G) := by
      calc
        (p ^ s * p ^ s) * Nat.card M = (p ^ s) ^ (n * Nat.card G + 2) := h
        _ = (p ^ s * p ^ s) * (p ^ s) ^ (n * Nat.card G) := by
          rw [pow_add, pow_two]
          exact Nat.mul_comm _ _
    exact Nat.mul_left_cancel (Nat.mul_pos
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) s)
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) s)) h'
  obtain ⟨eFree, hGenerators⟩ := exists_primePowerFreeEquiv_lifting_generators p s n σ
    Sp.toRepresentation rS.toAddMonoidHom hrS hKerS hActionS v hv hCardM
  refine ⟨eFree, Sp, rS, eReduced, eResidual, fun _ => Iff.rfl, fun _ => rfl,
    hrS, ?_, hActionS, fun _ => rfl, hFormula, hGenerators⟩
  intro x
  constructor
  · exact hKerS x
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    exact ZModModule.char_nsmul_eq_zero (n := p) (rS y)

end Representation
