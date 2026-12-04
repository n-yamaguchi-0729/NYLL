/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.GroupTheory.SplitSemidirect
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # Direct marked scalar lifts from a split source -/

public section

open ProCGroups

namespace JannsenWingberg

noncomputable section

variable {G T E D V : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group T] [TopologicalSpace T]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- Compatible continuous maps on the actual kernel and the chosen section assemble into
an original continuous homomorphism by the split-kernel multiplication formula. -/
theorem exists_continuousHom_of_splitKernel
    (π : G →ₜ* T) (s : T →ₜ* G) (hs : π.comp s = ContinuousMonoidHom.id T)
    (u : π.toMonoidHom.ker →ₜ* E) (ι : T →ₜ* E)
    (hEquiv : ∀ (t : T) (x : π.toMonoidHom.ker),
      u (MulAut.conjNormal (s t) x) = MulAut.conj (ι t) (u x)) :
    ∃ Φ : G →ₜ* E, (∀ x : π.toMonoidHom.ker, Φ x.1 = u x) ∧
      ∀ t : T, Φ (s t) = ι t := by
  let P := π.toMonoidHom.ker
  have hs' (t : T) : π (s t) = t := DFunLike.congr_fun hs t
  let n (g : G) : P := ⟨g * (s (π g))⁻¹, MonoidHom.mem_ker.mpr (by
    change π (g * (s (π g))⁻¹) = 1
    rw [map_mul, map_inv, hs', mul_inv_cancel])⟩
  have hn : Continuous n :=
    (continuous_id.mul (s.continuous_toFun.comp π.continuous_toFun).inv).subtype_mk _
  let action := (MulAut.conjNormal : G →* MulAut P).comp s.toMonoidHom
  let e : P ⋊[action] T ≃* G := splitKernelSemidirectMulEquiv π.toMonoidHom s.toMonoidHom
    (MonoidHom.ext hs')
  have he (g : G) : e.symm g = ⟨n g, π g⟩ :=
    e.symm_apply_eq.mpr (inv_mul_cancel_right g _).symm
  let f : P ⋊[action] T →* E := SemidirectProduct.lift u.toMonoidHom ι.toMonoidHom
    (fun t => MonoidHom.ext (hEquiv t))
  let g : G →* E := f.comp e.symm.toMonoidHom
  have hg (x : G) : g x = u (n x) * ι (π x) := by
    change f (e.symm x) = _
    rw [he]
    rfl
  have hgc : Continuous g := by
    have heq : (g : G → E) = fun x => u (n x) * ι (π x) := funext hg
    rw [heq]
    exact (u.continuous_toFun.comp hn).mul (ι.continuous_toFun.comp π.continuous_toFun)
  refine ⟨⟨g, hgc⟩, ?_, ?_⟩
  · intro x
    have hπ : π x.1 = 1 := x.2
    have hnx : n x.1 = x := Subtype.ext (by
      change x.1 * (s (π x.1))⁻¹ = x.1
      rw [hπ, map_one, inv_one, mul_one])
    exact (hg x.1).trans (by rw [hnx, hπ, map_one, mul_one])
  · intro t
    have hnt : n (s t) = 1 := Subtype.ext (by
      change s t * (s (π (s t)))⁻¹ = 1
      rw [hs', mul_inv_cancel])
    exact (hg (s t)).trans (by rw [hnt, hs', map_one, one_mul])

private theorem surjective_of_surjective_mod_powers {B N W : Type*}
    [Group B] [Group N] [Group W] (p : ℕ) (f : B →* N) (r : N →* W)
    (hComm : ∀ x y : N, Commute x y) (hExponent : ∀ x : N, x ^ p ^ 2 = 1)
    (hPowers : ∀ x : N, r x = 1 → ∃ y : N, y ^ p = x)
    (h : Function.Surjective (r.comp f)) : Function.Surjective f := by
  have hFactor (x : N) : ∃ (b : B) (y : N), f b * y ^ p = x := by
    obtain ⟨b, hb⟩ := h (r x)
    change r (f b) = r x at hb
    have hv : r ((f b)⁻¹ * x) = 1 := by rw [map_mul, map_inv, hb, inv_mul_cancel]
    obtain ⟨y, hy⟩ := hPowers _ hv
    exact ⟨b, y, (congrArg (fun a => f b * a) hy).trans (mul_inv_cancel_left _ _)⟩
  intro x
  obtain ⟨b, y, rfl⟩ := hFactor x
  obtain ⟨c, z, rfl⟩ := hFactor y
  refine ⟨b * c ^ p, ?_⟩
  rw [map_mul, map_pow, (hComm (f c) (z ^ p)).mul_pow, ← pow_mul, ← pow_two,
    hExponent, mul_one]

variable [Group D] [TopologicalSpace D]
  [Group V] [TopologicalSpace V]

/-- The marked scalar lift extends the two given coordinates and has the specified first-layer
reduction. Surjectivity follows from the power-kernel condition and exponent `p²`. -/
theorem exists_surjective_directMarkedScalarLift
    (p : ℕ) (π : G →ₜ* T) (s : T →ₜ* G) (hs : π.comp s = ContinuousMonoidHom.id T)
    (δ : T →ₜ* D) (hδ : Function.Surjective δ) (ρ : E →ₜ* D)
    (ι : T →ₜ* E) (hι : ρ.comp ι = δ)
    (u : π.toMonoidHom.ker →ₜ* ρ.toMonoidHom.ker)
    (hEquiv : ∀ (t : T) (x : π.toMonoidHom.ker),
      u (MulAut.conjNormal (s t) x) = MulAut.conjNormal (ι t) (u x))
    (r : ρ.toMonoidHom.ker →ₜ* V)
    (hComm : ∀ x y : ρ.toMonoidHom.ker, Commute x y)
    (hExponent : ∀ x : ρ.toMonoidHom.ker, x ^ p ^ 2 = 1)
    (hPowers : ∀ x : ρ.toMonoidHom.ker, r x = 1 → ∃ y : ρ.toMonoidHom.ker, y ^ p = x)
    (h : (δ.comp π).toMonoidHom.ker →ₜ* V) (hh : Function.Surjective h)
    (hWild : ∀ x : π.toMonoidHom.ker, r (u x) = h ⟨x.1, by
      change δ (π x.1) = 1
      rw [show π x.1 = 1 from x.2, map_one]⟩)
    (hTame : ∀ t : δ.toMonoidHom.ker, r ⟨ι t.1, (DFunLike.congr_fun hι t.1).trans t.2⟩ =
      h ⟨s t.1, by
        change δ (π (s t.1)) = 1
        rw [show π (s t.1) = t.1 from DFunLike.congr_fun hs t.1]
        exact t.2⟩) :
    ∃ (Φ : G →ₜ* E) (hΦ : ρ.comp Φ = δ.comp π),
      Function.Surjective Φ ∧ (∀ t : T, Φ (s t) = ι t) ∧
      ∀ x : (δ.comp π).toMonoidHom.ker,
        r ⟨Φ x.1, (DFunLike.congr_fun hΦ x.1).trans x.2⟩ = h x := by
  let N := ρ.toMonoidHom.ker
  let Γ := (δ.comp π).toMonoidHom.ker
  let u' : π.toMonoidHom.ker →ₜ* E :=
    ⟨N.subtype.comp u.toMonoidHom, continuous_subtype_val.comp u.continuous_toFun⟩
  obtain ⟨Φ, hΦP, hΦS⟩ := exists_continuousHom_of_splitKernel π s hs u' ι
    (fun t x => congrArg Subtype.val (hEquiv t x))
  have hs' (t : T) : π (s t) = t := DFunLike.congr_fun hs t
  have hι' (t : T) : ρ (ι t) = δ t := DFunLike.congr_fun hι t
  let n (x : G) : π.toMonoidHom.ker := ⟨x * (s (π x))⁻¹, by
    change π (x * (s (π x))⁻¹) = 1
    rw [map_mul, map_inv, hs', mul_inv_cancel]⟩
  have hn (x : G) : (n x : G) * s (π x) = x := inv_mul_cancel_right x _
  have hFormula (x : G) : Φ x = (u (n x) : E) * ι (π x) :=
    (congrArg Φ (hn x)).symm.trans ((map_mul Φ (n x : G) (s (π x))).trans
      (congrArg₂ (fun a b : E => a * b) (hΦP (n x)) (hΦS (π x))))
  have hΦ (x : G) : ρ (Φ x) = δ (π x) := by
    rw [hFormula, map_mul, hι', show ρ (u (n x) : E) = 1 from (u (n x)).2, one_mul]
  let F : Γ →* N := (Φ.toMonoidHom.comp Γ.subtype).codRestrict N
    (fun x => (hΦ x.1).trans x.2)
  have hF (x : Γ) : r (F x) = h x := by
    let t : δ.toMonoidHom.ker := ⟨π x.1, x.2⟩
    let a : Γ := ⟨(n x.1).1, by
      change δ (π (n x.1).1) = 1
      rw [show π (n x.1).1 = 1 from (n x.1).2, map_one]⟩
    let b : Γ := ⟨s t.1, by
      change δ (π (s t.1)) = 1
      rw [hs']
      exact t.2⟩
    have hxa : a * b = x := Subtype.ext (hn x.1)
    have hdeg (y : T) (hy : δ y = 1) : ι y ∈ N := (hι' y).trans hy
    have hImage : F x = u (n x.1) * ⟨ι t.1, hdeg t.1 t.2⟩ := Subtype.ext (hFormula x.1)
    rw [hImage, map_mul, hWild, hTame]
    exact (map_mul h a b).symm.trans (congrArg h hxa)
  have hFsurj : Function.Surjective F :=
    surjective_of_surjective_mod_powers p F r.toMonoidHom hComm hExponent hPowers
      (fun y => (hh y).imp (fun x hx => (hF x).trans hx))
  refine ⟨Φ, ContinuousMonoidHom.ext hΦ, ?_, hΦS, hF⟩
  intro y
  obtain ⟨t, ht⟩ := hδ (ρ y)
  let y₀ : N := ⟨y * (ι t)⁻¹, by
    change ρ (y * (ι t)⁻¹) = 1
    rw [map_mul, map_inv, hι', ht, mul_inv_cancel]⟩
  obtain ⟨x, hx⟩ := hFsurj y₀
  have hx' : Φ x.1 = y * (ι t)⁻¹ := congrArg Subtype.val hx
  refine ⟨x.1 * s t, ?_⟩
  rw [map_mul, hx', hΦS, inv_mul_cancel_right]

end

end JannsenWingberg
