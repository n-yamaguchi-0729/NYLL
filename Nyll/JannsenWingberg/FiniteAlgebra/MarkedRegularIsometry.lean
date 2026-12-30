/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.InvariantPrimitiveIsometry
public import Mathlib.RepresentationTheory.Intertwining
public import Nyll.JannsenWingberg.FiniteAlgebra.AdjointCorrection
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerRegularLifting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Marking an equivariant isometry of regular alternating forms -/

public section
noncomputable section

namespace ProCGroups.FiniteAlgebra

open scoped MonoidAlgebra

/-- Congruent invariant vectors with nonzero reduction are joined by an exact
isometry of the original integral pairing. The same supplied regular charts and
coefficient reduction are retained, and the resulting map is the identity on
that reduction. Only the residual pairing character is required to be trivial. -/
theorem exists_equivariant_isometry_joining_congruent_invariant_of_residual_trivial_twist
    (p s : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {G M V ι : Type*} [Group G] [Finite G] [Finite ι]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (reg : (Representation.free (ZMod (p ^ s)) G ι).Equiv ρ)
    (regp : (Representation.free (ZMod p) G ι).Equiv σ)
    (r : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (hr : Function.Surjective r)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (η : G →* (ZMod (p ^ s))ˣ)
    (hη : ∀ g, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)
      (η g : ZMod (p ^ s)) = 1)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (hAlt : B.toLinearMap.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (Bp : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (hPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) =
      Bp (r x) (r y))
    (x y : M) (hx : r x ≠ 0) (hxy : r x = r y)
    (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : ρ.Equiv ρ, (∀ z w, B (U z) (U w) = B z w) ∧
      (∀ z, r (U z) = r z) ∧ U x = y := by
  classical
  let R := ZMod (p ^ s)
  let k := ZMod p
  let red : R →+* k := ZMod.castHom (dvd_pow_self p hs.ne') k
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  obtain ⟨c, hc⟩ := regularFunctionCoordinates ρ reg
  let : Finite M := Finite.of_equiv (G → ι → R) c.toEquiv
  let : Module.Projective R M := Module.Projective.of_equiv' c
  let τ : G →* M ≃ₗ[R] M :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R M).toMonoidHom.comp ρ.asGroupHom
  have hτ (g : G) (z : M) : τ g z = ρ g z := rfl
  have hBpAlt : Bp.toLinearMap.IsAlt := by
    intro z
    obtain ⟨w, rfl⟩ := hr z
    change Bp (r w) (r w) = 0
    rw [← hPair]
    have hBww : B w w = 0 := hAlt.self_eq_zero w
    exact (congrArg red hBww).trans (map_zero red)
  have hBpAction (g : G) (z w : V) : Bp (σ g z) (σ g w) = Bp z w := by
    obtain ⟨z, rfl⟩ := hr z
    obtain ⟨w, rfl⟩ := hr w
    rw [← hAction, ← hAction, ← hPair, hBAction, map_mul, hη, one_mul, hPair]
  have hTwo : IsUnit (2 : k) := by
    apply (ZMod.isUnit_iff_coprime 2 p).mpr
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact hp.ne_one h
    · exact hp2 h
  let const : (ι → R) →ₗ[R] (G → ι → R) := LinearMap.pi (fun _ => LinearMap.id)
  let Q : Module.End R M := c.toLinearMap.comp
    (const.comp ((LinearMap.proj (1 : G)).comp c.symm.toLinearMap))
  have hQInv (z : M) (g : G) : ρ g (Q z) = Q z := by
    change ρ g (c (fun _ => c.symm z 1)) = c (fun _ => c.symm z 1)
    exact (hc g (fun _ => c.symm z 1)).symm
  have hShift (g : G) (z : M) :
      c.symm (ρ g z) = fun t => c.symm z (g⁻¹ * t) := by
    apply c.injective
    rw [c.apply_symm_apply, hc, c.apply_symm_apply]
  have hQFix (z : M) (hz : ∀ g, ρ g z = z) : Q z = z := by
    have hConst (t : G) : c.symm z t = c.symm z 1 := by
      have h := congrFun (hShift t z) t
      change c.symm (ρ t z) t = c.symm z (t⁻¹ * t) at h
      rw [hz, inv_mul_cancel] at h
      exact h
    change c (fun _ => c.symm z 1) = z
    exact c.toEquiv.eq_symm_apply.mp (funext fun t => (hConst t).symm)
  have hRedP (j : ℕ) (z : M) : r ((p : R) ^ (j + 1) • z) = 0 := by
    rw [r.map_smulₛₗ, map_pow, map_natCast, ZMod.natCast_self,
      zero_pow (Nat.succ_ne_zero j), zero_smul]
  have hApprox (i : ℕ) : ∃ U : ρ.Equiv ρ,
      (∀ z w, B (U z) (U w) = B z w) ∧ (∀ z, r (U z) = r z) ∧
      ∃ v : M, (p : R) ^ (i + 1) • v = y - U x := by
    induction i with
    | zero =>
      obtain ⟨v, hv⟩ := hKer (y - x) (by rw [map_sub, ← hxy, sub_self])
      refine ⟨Representation.Equiv.refl ρ, (fun _ _ => rfl), (fun _ => rfl), v, ?_⟩
      change (p : R) ^ 1 • v = y - x
      simpa only [pow_one, Nat.cast_smul_eq_nsmul] using hv
    | succ i ih =>
      obtain ⟨U, hUForm, hURed, v, hv⟩ := ih
      have hUX (g : G) : ρ g (U x) = U x :=
        (DFunLike.congr_fun (U.toIntertwiningMap.isIntertwining' g) x).symm.trans
          (congrArg U (hX g))
      let δ : M := Q v
      have hδ (g : G) : ρ g δ = δ := hQInv v g
      have hpδ : (p : R) ^ (i + 1) • δ = y - U x := by
        calc
          (p : R) ^ (i + 1) • δ = Q ((p : R) ^ (i + 1) • v) :=
            (map_smul Q ((p : R) ^ (i + 1)) v).symm
          _ = Q (y - U x) := congrArg Q hv
          _ = y - U x := hQFix (y - U x) (fun g => by rw [map_sub, hY, hUX])
      have hRX : r (U x) ≠ 0 := by rw [hURed]; exact hx
      have hRXInv (g : G) : σ g (r (U x)) = r (U x) :=
        (hAction g (U x)).symm.trans (congrArg r (hUX g))
      have hRδInv (g : G) : σ g (r δ) = r δ :=
        (hAction g δ).symm.trans (congrArg r (hδ g))
      obtain ⟨D, hDAction, hDSkew, hDxy⟩ :=
        exists_equivariant_skewEndomorphism_joining_invariant_of_trivial_twist
          (R := ZMod p) (M := V) (G := G) (ι := ι)
          σ regp Bp hBpAlt hBpAction hTwo (r (U x)) (r δ) hRX hRXInv hRδInv
      let D' : σ.IntertwiningMap σ :=
        D.intertwiningMap_of_isIntertwiningMap σ σ hDAction
      obtain ⟨A, hA⟩ := Representation.exists_primePowerEndomorphism_lift
        p s ρ σ reg r.toAddMonoidHom hr hAction D'
      have hA' (z : M) : r (A z) = D (r z) := hA z
      have hASkew (z w : M) : red (B (A z) w + B z (A w)) = 0 := by
        rw [map_add, hPair, hPair, hA', hA']
        exact hDSkew (r z) (r w)
      have hZero : r (δ - A (U x)) = 0 := by
        rw [map_sub, hA', hDxy, sub_self]
      obtain ⟨w, hw⟩ := hKer (δ - A (U x)) hZero
      have hw' : (p : R) • w = δ - A (U x) := by
        simpa only [Nat.cast_smul_eq_nsmul] using hw
      obtain ⟨L, hLAction, hLForm, hLDiv⟩ :=
        exists_equivariant_isometry_of_residual_skew_endomorphism p s i hp2 hs τ η B hAlt
          (fun g z w => by simpa only [hτ] using hBAction g z w) A.toLinearMap
          (fun g z => by
            simpa only [hτ, LinearMap.comp_apply] using
              DFunLike.congr_fun (A.isIntertwining' g) z) hASkew
      have hLRed (z : M) : r (L z) = r z := by
        obtain ⟨w, hw⟩ := hLDiv z
        have h := congrArg r hw
        rw [hRedP (i + 1), map_sub, map_add, hRedP i, add_zero] at h
        exact sub_eq_zero.mp h.symm
      let L' : ρ.Equiv ρ := Representation.Equiv.mk L
        (fun g => LinearMap.ext fun z => hLAction g z)
      obtain ⟨z, hz⟩ := hLDiv (U x)
      change (p : R) ^ (i + 2) • z =
        L (U x) - (U x + (p : R) ^ (i + 1) • A (U x)) at hz
      refine ⟨U.trans L', (fun z w => (hLForm (U z) (U w)).trans (hUForm z w)),
        (fun z => (hLRed (U z)).trans (hURed z)), w - z, ?_⟩
      change (p : R) ^ (i + 2) • (w - z) = y - L (U x)
      have hpw : (p : R) ^ (i + 2) • w =
          (p : R) ^ (i + 1) • ((p : R) • w) := by
        rw [← mul_smul, ← pow_succ]
      rw [smul_sub, hpw, hw', hz, smul_sub, hpδ]
      abel
  obtain ⟨U, hUForm, hURed, v, hv⟩ := hApprox (s - 1)
  have hExp : s - 1 + 1 = s := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hs)
  rw [hExp, ← Nat.cast_pow, ZMod.natCast_self, zero_smul] at hv
  exact ⟨U, hUForm, hURed, (sub_eq_zero.mp hv.symm).symm⟩

/-- An equivariant isometry of the specified residual forms lifts to an
isometry of the original integral forms. Its reduction is the given residual
map itself. The lift uses the supplied regular module and the original
coefficient reduction, then corrects the pullback of the second form. -/
theorem exists_equivariant_isometry_lifting_residual
    (p s : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {G M V ι : Type*} [Group G] [Finite G] [Finite ι]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (reg : (Representation.free (ZMod (p ^ s)) G ι).Equiv ρ)
    (r : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (hr : Function.Surjective r)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (C : M →ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (hBAlt : B.toLinearMap.IsAlt) (hCAlt : C.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (hCAction : ∀ g x y, C (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * C x y)
    (bp cp : V →ₗ[ZMod p] Module.Dual (ZMod p) V)
    (hBPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) =
      bp (r x) (r y))
    (hCPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C x y) =
      cp (r x) (r y))
    (E : σ.Equiv σ) (hE : ∀ x y, cp (E x) (E y) = bp x y) :
    ∃ F : ρ.Equiv ρ, (∀ x y, C (F x) (F y) = B x y) ∧
      ∀ x, r (F x) = E (r x) := by
  classical
  let R := ZMod (p ^ s)
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  obtain ⟨c, _⟩ := regularFunctionCoordinates ρ reg
  let : Finite M := Finite.of_equiv (G → ι → R) c.toEquiv
  let : Module.Projective R M := Module.Projective.of_equiv' c
  obtain ⟨A, hA⟩ := Representation.exists_primePowerEndomorphism_lift
    (G := G) (M := M) (V := V) (ι := ι)
    p s ρ σ reg r.toAddMonoidHom hr hAction E.toIntertwiningMap
  have hA' (x : M) : r (A x) = E (r x) := hA x
  have hLift (y : M) : ∃ x : M, ∃ z : M, y = A x + p • z := by
    obtain ⟨x, hx⟩ := hr (E.symm (r y))
    have hZero : r (y - A x) = 0 := by
      rw [map_sub, hA', hx, E.apply_symm_apply, sub_self]
    obtain ⟨z, hz⟩ := hKer (y - A x) hZero
    exact ⟨x, z, (sub_eq_iff_eq_add.mp hz.symm).trans (add_comm _ _)⟩
  have hBij : Function.Bijective A :=
    primePowerLinearMap_bijective_of_remainders_card p s A.toLinearMap hLift rfl
  let a : ρ.Equiv ρ := A.ofBijective hBij
  have ha (x : M) : r (a x) = E (r x) := hA' x
  have haAction (g : G) (x : M) : a (ρ g x) = ρ g (a x) :=
    DFunLike.congr_fun (a.toIntertwiningMap.isIntertwining' g) x
  let C' : M →ₗ[R] Module.Dual R M :=
    a.toLinearMap.dualMap.comp (C.comp a.toLinearMap)
  have hC' (x y : M) : C' x y = C (a x) (a y) := rfl
  have hC'Alt : C'.IsAlt := by
    intro x
    exact hCAlt.self_eq_zero (a x)
  have hC'Action (g : G) (x y : M) :
      C' (ρ g x) (ρ g y) = (η g : R) * C' x y := by
    rw [hC', hC', haAction, haAction, hCAction]
  have hReduction (x y : M) :
      ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C' x y) =
        ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) := by
    rw [hC', hCPair, ha, ha, hE, ← hBPair]
  let τ : G →* M ≃ₗ[R] M :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R M).toMonoidHom.comp ρ.asGroupHom
  have hτ (g : G) (x : M) : τ g x = ρ g x := rfl
  obtain ⟨U, hUAction, hUForm, _, hUDiv⟩ :=
    exists_equivariant_isometry_of_primePower_reduction p s hp2 hs
      (M := M) (G := G) τ η B C' hBAlt hC'Alt
      (fun g x y => by simpa only [hτ] using hBAction g x y)
      (fun g x y => by simpa only [hτ] using hC'Action g x y) hReduction
  let U' : ρ.Equiv ρ := Representation.Equiv.mk U
    (fun g => LinearMap.ext fun x => hUAction g x)
  have hURed (x : M) : r (U x) = r x := by
    obtain ⟨z, hz⟩ := hUDiv x
    have h := congrArg r hz
    rw [r.map_smulₛₗ, map_natCast, ZMod.natCast_self, zero_smul, map_sub] at h
    exact sub_eq_zero.mp h.symm
  refine ⟨U'.trans a, (fun x y => hUForm x y), ?_⟩
  intro x
  change r (a (U x)) = E (r x)
  rw [ha, hURed]

/-- A specified residual isometry between two actual regular modules lifts
through their original reductions. The integral regular charts need not have
been chosen compatibly: the native additive descent constructs the comparison
of their residual charts before applying the exact equivariant correction. -/
theorem exists_equivariant_isometry_between_primePower_reductions
    (p s : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {G M V P W ι : Type*} [Group G] [Finite G] [Finite ι]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup P] [Module (ZMod (p ^ s)) P]
    [AddCommGroup W] [Module (ZMod p) W]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (τ : Representation (ZMod (p ^ s)) G P) (υ : Representation (ZMod p) G W)
    (reg : (Representation.free (ZMod (p ^ s)) G ι).Equiv ρ)
    (regP : (Representation.free (ZMod (p ^ s)) G ι).Equiv τ)
    (r : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (rP : P →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] W)
    (hr : Function.Surjective r) (hrP : Function.Surjective rP)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hKerP : ∀ x : P, rP x = 0 → ∃ y : P, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (hActionP : ∀ g x, rP (τ g x) = υ g (rP x))
    (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (C : P →ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) P)
    (hBAlt : B.toLinearMap.IsAlt) (hCAlt : C.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (hCAction : ∀ g x y, C (τ g x) (τ g y) = (η g : ZMod (p ^ s)) * C x y)
    (bp : V →ₗ[ZMod p] Module.Dual (ZMod p) V)
    (cp : W →ₗ[ZMod p] Module.Dual (ZMod p) W)
    (hBPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) =
      bp (r x) (r y))
    (hCPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C x y) =
      cp (rP x) (rP y))
    (E : σ.Equiv υ) (hE : ∀ x y, cp (E x) (E y) = bp x y) :
    ∃ F : ρ.Equiv τ, (∀ x y, C (F x) (F y) = B x y) ∧
      ∀ x, rP (F x) = E (r x) := by
  classical
  let R := ZMod (p ^ s)
  let k := ZMod p
  let e : ρ.Equiv τ := reg.symm.trans regP
  have heAction (g : G) (x : M) : e (ρ g x) = τ g (e x) :=
    DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
  let t : M →+ W := rP.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom
  have hKerLe : r.toAddMonoidHom.ker ≤ t.ker := by
    intro x hx
    obtain ⟨y, hy⟩ := hKer x (AddMonoidHom.mem_ker.mp hx)
    change rP (e x) = 0
    rw [← hy, map_nsmul, map_nsmul]
    exact ZModModule.char_nsmul_eq_zero (n := p) (rP (e y))
  let l : V →+ W := r.toAddMonoidHom.liftOfSurjective hr ⟨t, hKerLe⟩
  let j : V →ₗ[k] W := l.toZModLinearMap p
  have hj (x : M) : j (r x) = rP (e x) :=
    r.toAddMonoidHom.liftOfRightInverse_comp_apply
      (Function.surjInv hr) (Function.rightInverse_surjInv hr) ⟨t, hKerLe⟩ x
  have hjInj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro v hv
    obtain ⟨x, rfl⟩ := hr v
    obtain ⟨y, hy⟩ := hKerP (e x) ((hj x).symm.trans hv)
    have hx : p • e.symm y = x := by
      have h := congrArg e.symm hy
      rw [map_nsmul, e.symm_apply_apply] at h
      exact h
    rw [← hx, map_nsmul]
    exact ZModModule.char_nsmul_eq_zero (n := p) (r (e.symm y))
  have hjSurj : Function.Surjective j := by
    intro w
    obtain ⟨y, hy⟩ := hrP w
    refine ⟨r (e.symm y), ?_⟩
    rw [hj, e.apply_symm_apply, hy]
  have hjAction (g : G) (v : V) : j (σ g v) = υ g (j v) := by
    obtain ⟨x, rfl⟩ := hr v
    rw [← hAction, hj, hj, heAction, hActionP]
  let J : σ.Equiv υ := Representation.Equiv.mk
    (LinearEquiv.ofBijective j ⟨hjInj, hjSurj⟩) (fun g => LinearMap.ext (hjAction g))
  have hJ (x : M) : J (r x) = rP (e x) := hj x
  let C' : M →ₗ[R] Module.Dual R M :=
    e.toLinearMap.dualMap.comp (C.comp e.toLinearMap)
  have hC' (x y : M) : C' x y = C (e x) (e y) := rfl
  have hC'Alt : C'.IsAlt := fun x => hCAlt.self_eq_zero (e x)
  have hC'Action (g : G) (x y : M) :
      C' (ρ g x) (ρ g y) = (η g : R) * C' x y := by
    rw [hC', hC', heAction, heAction, hCAction]
  let cp' : V →ₗ[k] Module.Dual k V :=
    J.toLinearMap.dualMap.comp (cp.comp J.toLinearMap)
  have hCPair' (x y : M) :
      ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C' x y) = cp' (r x) (r y) := by
    change ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C (e x) (e y)) =
      cp (J (r x)) (J (r y))
    rw [hCPair, hJ, hJ]
  let E' : σ.Equiv σ := E.trans J.symm
  have hE' (x y : V) : cp' (E' x) (E' y) = bp x y := by
    change cp (J (J.symm (E x))) (J (J.symm (E y))) = bp x y
    rw [J.apply_symm_apply, J.apply_symm_apply]
    exact hE x y
  obtain ⟨F, hFForm, hFRed⟩ := exists_equivariant_isometry_lifting_residual
    p s hp2 hs ρ σ reg r hr hKer hAction η B C' hBAlt hC'Alt
    hBAction hC'Action bp cp' hBPair hCPair' E' hE'
  refine ⟨F.trans e, hFForm, fun x => ?_⟩
  change rP (e (F x)) = E (r x)
  rw [← hJ, hFRed]
  exact J.apply_symm_apply (E (r x))

/-- Primitive invariant vectors in the original prime-power regular module
are joined by an isometry of its actual perfect alternating pairing. The supplied
normal prime-to-`p` subgroup and cyclic prime-power quotient cover both possible
restrictions of the residual pairing character. -/
theorem exists_equivariant_isometry_joining_primitive_of_primePower_normal_cyclic_quotient
    (p s a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {G M V ι : Type*} [Group G] [Finite G] [Finite ι]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (reg : (Representation.free (ZMod (p ^ s)) G ι).Equiv ρ)
    (regp : (Representation.free (ZMod p) G ι).Equiv σ)
    (r : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (hr : Function.Surjective r)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (hN : Nat.Coprime p (Nat.card N)) (hCard : Nat.card (G ⧸ N) = p ^ a)
    (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (hAlt : B.toLinearMap.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (Bp : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (hPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) =
      Bp (r x) (r y))
    (x y : M) (hx : ∃ f : Module.Dual (ZMod (p ^ s)) M, f x = 1)
    (hy : ∃ f : Module.Dual (ZMod (p ^ s)) M, f y = 1)
    (hX : ∀ g, ρ g x = x) (hY : ∀ g, ρ g y = y) :
    ∃ U : ρ.Equiv ρ, (∀ z w, B (U z) (U w) = B z w) ∧ U x = y := by
  classical
  let R := ZMod (p ^ s)
  let k := ZMod p
  let red : R →+* k := ZMod.castHom (dvd_pow_self p hs.ne') k
  let ηp : G →* kˣ := (Units.map red.toMonoidHom).comp η
  have hηp (g : G) : (ηp g : k) = red (η g : R) := rfl
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero s := ⟨hs.ne'⟩
  let : Fintype N := Fintype.ofFinite N
  let : IsLocalHom red := ZMod.isLocalHom_castHom_pow hs.ne'
  by_cases hNontrivial : ∃ n : N, (ηp n.val : k) ≠ 1
  · obtain ⟨n, hn⟩ := hNontrivial
    have hNUnit : IsUnit (Fintype.card N : R) := by
      apply (ZMod.isUnit_iff_coprime _ (p ^ s)).mpr
      simpa only [Nat.card_eq_fintype_card] using hN.symm.pow_right s
    have hnUnit : IsUnit ((η n.val : R) - 1) := by
      apply IsUnit.of_map red
      apply isUnit_iff_ne_zero.mpr
      rw [map_sub, map_one]
      exact sub_ne_zero.mpr (fun h => hn ((hηp n.val).trans h))
    let τ : G →* M ≃ₗ[R] M :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R M).toMonoidHom.comp ρ.asGroupHom
    have hτ (g : G) (z : M) : τ g z = ρ g z := rfl
    obtain ⟨c, hc⟩ := regularFunctionCoordinates ρ reg
    obtain ⟨U, hUAction, hUForm, hUxy⟩ :=
      exists_equivariant_isometry_joining_primitive_of_nontrivial_inertia
        τ c (fun g f => (hc g f).trans (hτ g (c f)).symm) N hNUnit η ⟨n, hnUnit⟩
        B hAlt (fun g z w => by simpa only [hτ] using hBAction g z w) x y hx hy
        (fun g => (hτ g x).trans (hX g)) (fun g => (hτ g y).trans (hY g))
    exact ⟨Representation.Equiv.mk U (fun g => LinearMap.ext (hUAction g)), hUForm, hUxy⟩
  have hηN (n : N) : (ηp n.val : k) = 1 := by
    by_contra h
    exact hNontrivial ⟨n, h⟩
  have hη (g : G) : red (η g : R) = 1 := by
    have hMem : g ^ (p ^ a) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      calc
        (QuotientGroup.mk' N) (g ^ (p ^ a)) =
            ((QuotientGroup.mk' N) g) ^ (p ^ a) := map_pow _ _ _
        _ = 1 := by rw [← hCard, pow_card_eq_one']
    have hPow : (ηp g : k) ^ (p ^ a) = 1 := by
      simpa only [map_pow, Units.val_pow_eq_pow_val] using hηN ⟨g ^ (p ^ a), hMem⟩
    have hZero : ((ηp g : k) - 1) ^ (p ^ a) = 0 := by
      rw [sub_pow_char_pow, hPow, one_pow, sub_self]
    exact (hηp g).symm.trans (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hZero))
  have hBpAlt : Bp.toLinearMap.IsAlt := by
    intro z
    obtain ⟨w, rfl⟩ := hr z
    change Bp (r w) (r w) = 0
    rw [← hPair]
    exact (congrArg red (hAlt.self_eq_zero w)).trans (map_zero red)
  have hBpAction (g : G) (z w : V) :
      Bp (σ g z) (σ g w) = (ηp g : k) * Bp z w := by
    obtain ⟨z, rfl⟩ := hr z
    obtain ⟨w, rfl⟩ := hr w
    rw [← hAction, ← hAction, ← hPair, hBAction, map_mul, hPair, hηp]
  have hPrimitive (z : M) (hz : ∃ f : Module.Dual R M, f z = 1) : r z ≠ 0 := by
    obtain ⟨f, hf⟩ := hz
    obtain ⟨w, hw⟩ := B.surjective f
    intro hZero
    have hOne : (1 : k) = 0 := by
      calc
        1 = red (B w z) := by rw [hw, hf, map_one]
        _ = Bp (r w) (r z) := hPair w z
        _ = 0 := by rw [hZero, map_zero]
    exact one_ne_zero hOne
  obtain ⟨E, hEForm, hExy⟩ :=
    exists_equivariant_isometry_joining_invariant_of_normal_cyclic_quotient p a hp2
      σ regp N hN hCard ηp Bp hBpAlt hBpAction (r x) (r y)
      (hPrimitive x hx) (hPrimitive y hy)
      (fun g => (hAction g x).symm.trans (congrArg r (hX g)))
      (fun g => (hAction g y).symm.trans (congrArg r (hY g)))
  obtain ⟨F, hFForm, hFRed⟩ := exists_equivariant_isometry_lifting_residual
    p s hp2 hs ρ σ reg r hr hKer hAction η B B.toLinearMap hAlt hAlt
    hBAction hBAction Bp.toLinearMap Bp.toLinearMap hPair hPair E hEForm
  have hFxy : r (F x) = r y := (hFRed x).trans hExy
  have hFX (g : G) : ρ g (F x) = F x :=
    (DFunLike.congr_fun (F.toIntertwiningMap.isIntertwining' g) x).symm.trans
      (congrArg F (hX g))
  obtain ⟨U, hUForm, _, hUxy⟩ :=
    exists_equivariant_isometry_joining_congruent_invariant_of_residual_trivial_twist
      p s hp2 hs ρ σ reg regp r hr hKer hAction η hη B hAlt hBAction Bp hPair
      (F x) y (fun h => hPrimitive y hy (hFxy.symm.trans h)) hFxy hFX hY
  exact ⟨F.trans U, fun z w => (hUForm (F z) (F w)).trans (hFForm z w), hUxy⟩

/-- A residual isometry of the actual regular forms constructs an integral
isometry preserving their surjective marked functionals exactly. The two original
reductions and the integral forms are retained, and both character cases on the
actual normal prime-to-`p` subgroup are covered. -/
theorem exists_primePower_marked_isometry_of_regular
    (p s a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {G M V P W ι : Type*} [Group G] [Finite G] [Finite ι]
    [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup P] [Module (ZMod (p ^ s)) P]
    [AddCommGroup W] [Module (ZMod p) W]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (τ : Representation (ZMod (p ^ s)) G P) (υ : Representation (ZMod p) G W)
    (reg : (Representation.free (ZMod (p ^ s)) G ι).Equiv ρ)
    (regp : (Representation.free (ZMod p) G ι).Equiv σ)
    (regP : (Representation.free (ZMod (p ^ s)) G ι).Equiv τ)
    (r : M →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] V)
    (rP : P →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] W)
    (hr : Function.Surjective r) (hrP : Function.Surjective rP)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hKerP : ∀ x : P, rP x = 0 → ∃ y : P, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (hActionP : ∀ g x, rP (τ g x) = υ g (rP x))
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
    (hN : Nat.Coprime p (Nat.card N)) (hCard : Nat.card (G ⧸ N) = p ^ a)
    (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (C : P →ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) P)
    (hAlt : B.toLinearMap.IsAlt) (hCAlt : C.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (hCAction : ∀ g x y, C (τ g x) (τ g y) = (η g : ZMod (p ^ s)) * C x y)
    (Bp : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
    (hPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y) =
      Bp (r x) (r y))
    (cp : W →ₗ[ZMod p] Module.Dual (ZMod p) W)
    (hCPair : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C x y) =
      cp (rP x) (rP y))
    (E : σ.Equiv υ) (hE : ∀ x y, cp (E x) (E y) = Bp x y)
    (β : Module.Dual (ZMod (p ^ s)) M) (γ : Module.Dual (ZMod (p ^ s)) P)
    (hβ : Function.Surjective β) (hγ : Function.Surjective γ)
    (hβAction : ∀ g x, β (ρ g x) = (η g : ZMod (p ^ s)) * β x)
    (hγAction : ∀ g x, γ (τ g x) = (η g : ZMod (p ^ s)) * γ x) :
    ∃ f : ρ.Equiv τ, (∀ x y, C (f x) (f y) = B x y) ∧
      ∀ x, γ (f x) = β x := by
  let R := ZMod (p ^ s)
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨e, he, _⟩ := exists_equivariant_isometry_between_primePower_reductions
    p s hp2 hs ρ σ τ υ reg regP r rP hr hrP hKer hKerP hAction hActionP
    η B C hAlt hCAlt hBAction hCAction Bp.toLinearMap cp hPair hCPair E hE
  let γ' : Module.Dual R M := γ.comp e.toLinearMap
  have hγ' : Function.Surjective γ' := hγ.comp e.surjective
  have hNonzero (φ : Module.Dual R M) (hφ : Function.Surjective φ) : φ ≠ 0 := by
    intro hZero
    obtain ⟨z, hz⟩ := hφ 1
    have hz0 : φ z = 0 := by rw [hZero, LinearMap.zero_apply]
    exact (Nat.one_lt_pow hs.ne' (Fact.out : p.Prime).one_lt).ne'
      (ZMod.one_eq_zero_iff.mp (hz.symm.trans hz0))
  have hγAction' (g : G) (x : M) : γ' (ρ g x) = (η g : R) * γ' x := by
    change γ (e (ρ g x)) = (η g : R) * γ (e x)
    have heAction : e (ρ g x) = τ g (e x) :=
      DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
    rw [heAction]
    exact hγAction g (e x)
  obtain ⟨x, _, hX, hxEval⟩ := exists_invariant_vector_of_equivariant_functional
    ρ η B hAlt hBAction β (hNonzero β hβ) hβAction
  obtain ⟨y, _, hY, hyEval⟩ := exists_invariant_vector_of_equivariant_functional
    ρ η B hAlt hBAction γ' (hNonzero γ' hγ') hγAction'
  have hx : ∃ f : Module.Dual R M, f x = 1 := by
    obtain ⟨z, hz⟩ := hβ 1
    exact ⟨B z, (hxEval z).trans hz⟩
  have hy : ∃ f : Module.Dual R M, f y = 1 := by
    obtain ⟨z, hz⟩ := hγ' 1
    exact ⟨B z, (hyEval z).trans hz⟩
  obtain ⟨U, hUForm, hUxy⟩ :=
    exists_equivariant_isometry_joining_primitive_of_primePower_normal_cyclic_quotient
      p s a hp2 hs ρ σ reg regp r hr hKer hAction N hN hCard η
      B hAlt hBAction Bp hPair x y hx hy hX hY
  refine ⟨U.trans e, fun z w => (he (U z) (U w)).trans (hUForm z w), fun z => ?_⟩
  change γ' (U z) = β z
  rw [← hyEval (U z), ← hUxy, hUForm, hxEval]

variable {R G M P : Type*} [Field R] [Group G] [Finite G]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- An equivariant isometry can be chosen to preserve the two nonzero marked
functionals that transform by the pairing character, if the first representation
is a finite sum of regular copies and the character is nontrivial on finite normal inertia. -/
theorem exists_marked_isometry_of_regular {ι : Type*} [Finite ι]
    (ρ : Representation R G M) (σ : Representation R G P)
    (reg : (Representation.free R G ι).Equiv ρ)
    (N : Subgroup G) [N.Normal] [Fintype N] (hN : (Fintype.card N : R) ≠ 0)
    (η : G →* Rˣ) (hn : ∃ n : N, (η n.val : R) ≠ 1)
    (B : M ≃ₗ[R] Module.Dual R M) (C : P ≃ₗ[R] Module.Dual R P)
    (hAlt : B.toLinearMap.IsAlt)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = (η g : R) * B x y)
    (e : ρ.Equiv σ) (he : ∀ x y, C (e x) (e y) = B x y)
    (β : Module.Dual R M) (γ : Module.Dual R P) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hβAction : ∀ g x, β (ρ g x) = (η g : R) * β x)
    (hγAction : ∀ g x, γ (σ g x) = (η g : R) * γ x) :
    ∃ a : ρ.Equiv σ, (∀ x y, C (a x) (a y) = B x y) ∧ ∀ x, γ (a x) = β x := by
  let γ' := γ.comp e.toLinearMap
  have hγ' : γ' ≠ 0 := by
    intro hz
    apply hγ
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun hz y
  have hγAct (g : G) (x : M) : γ' (ρ g x) = (η g : R) * γ' x := by
    change γ (e (ρ g x)) = (η g : R) * γ (e x)
    have hρσ : e (ρ g x) = σ g (e x) :=
      DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
    rw [hρσ]
    exact hγAction g (e x)
  obtain ⟨x, hx, hxInv, hxEval⟩ :=
    exists_invariant_vector_of_equivariant_functional ρ η B hAlt hB β hβ hβAction
  obtain ⟨y, hy, hyInv, hyEval⟩ :=
    exists_invariant_vector_of_equivariant_functional ρ η B hAlt hB γ' hγ' hγAct
  let τ : G →* M ≃ₗ[R] M :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R M).toMonoidHom.comp ρ.asGroupHom
  have hτ (g : G) (v : M) : τ g v = ρ g v := rfl
  obtain ⟨d, hd⟩ := regularFunctionCoordinates ρ reg
  obtain ⟨U, hU, hIso, hxy⟩ := exists_equivariant_isometry_joining_invariant_of_nontrivial_inertia
    τ d (fun g f => (hd g f).trans (hτ g (d f)).symm) N hN η hn B hAlt
    (fun g u v => by simpa only [hτ] using hB g u v) x y hx hy
    (fun g => (hτ g x).trans (hxInv g)) (fun g => (hτ g y).trans (hyInv g))
  let U' := Representation.Equiv.mk U (fun g => LinearMap.ext fun v => hU g v)
  refine ⟨U'.trans e, fun u v => (he (U u) (U v)).trans (hIso u v), fun u => ?_⟩
  change γ' (U u) = β u
  rw [← hyEval (U u), ← hxy, hIso, hxEval]

end ProCGroups.FiniteAlgebra
