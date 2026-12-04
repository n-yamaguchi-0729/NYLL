/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearMap
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.JannsenWingberg.Arithmetic.InitialTameStage
import Nyll.JannsenWingberg.Tame.TameCharacters
import Nyll.JannsenWingberg.Arithmetic.TameKummerEvaluation

/-! # Marked arithmetic evaluation at an unramified Frobenius power -/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open ArithmeticTame SchemeTheory ClassFormation ProCGroups ProCGroups.ProC

universe u

/-- The given section and factorial tame stage determine the original Frobenius
power and its normalized integral degree. Evaluation is invariant for every
cyclic coefficient dividing a power of the same tame residue cardinality. -/
theorem exists_markedUnramifiedCoordinates (q : ℕ) (n : ℕ+) (r : ℕ)
    (hDiv : (n : ℕ) ∣ q ^ r) {G : Type u} [Group G] [TopologicalSpace G]
    (π : G →ₜ* TamePresentation.Carrier q) (s : TamePresentation.Carrier q →ₜ* G)
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    {M : ℕ} (hM : 0 < M) (m : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier q))
    (hJ : (J : Subgroup (TamePresentation.Carrier q)) = TamePresentation.stageKernel q M m) :
    let Γ := (markedPreimage π J : Subgroup G)
    ∃ (a : Γ) (d : Γ →ₜ* ZHatMul),
      (a : G) = s (TamePresentation.sigma q ^ TamePresentation.frobeniusPeriod M m) ∧
      d a = Multiplicative.ofAdd (1 : ZHat) ∧
      (∀ x : Γ, (x : G) ∈ π.toMonoidHom.ker → d x = 1) ∧
      (∀ (g : G) (x : Γ), d (MulAut.conjNormal g x) = d x) ∧
      ∀ (t : TamePresentation.Carrier q) (c : Γ →ₜ* Multiplicative (ZMod (n : ℕ))),
        c (MulAut.conjNormal (s t) a) = c a := by
  intro Γ
  let : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  let f := TamePresentation.frobeniusPeriod M m
  have hf : 0 < f := TamePresentation.frobeniusPeriod_pos hM m
  have hDeg : ∃ d : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* ZHatMul,
      (∀ t : (J : Subgroup (TamePresentation.Carrier q)),
        zHatMulNat f (d t).toAdd = (TamePresentation.degree q
          (t : TamePresentation.Carrier q)).toAdd) ∧
      ∃ a : (J : Subgroup (TamePresentation.Carrier q)),
        (a : TamePresentation.Carrier q) = TamePresentation.sigma q ^ f ∧
        d a = Multiplicative.ofAdd (1 : ZHat) := by
    rw [hJ]
    exact TamePresentation.exists_stage_unramifiedDegree q hM m
  obtain ⟨d, hd, a, ha, hda⟩ := hDeg
  have hdinv (t : TamePresentation.Carrier q)
      (x : (J : Subgroup (TamePresentation.Carrier q))) :
      d (MulAut.conjNormal t x) = d x := by
    apply Multiplicative.toAdd.injective
    apply zHatMulNat_injective hf
    rw [hd, hd]
    apply congrArg Multiplicative.toAdd
    change TamePresentation.degree q (t * (x : TamePresentation.Carrier q) * t⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  let j : Γ →ₜ* (J : Subgroup (TamePresentation.Carrier q)) :=
    ⟨(π.toMonoidHom.comp Γ.subtype).codRestrict (J : Subgroup (TamePresentation.Carrier q))
      (fun x => x.2), (π.continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  let i : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* Γ :=
    ⟨(s.toMonoidHom.comp (J : Subgroup (TamePresentation.Carrier q)).subtype).codRestrict Γ
      (fun x => by
        change π (s (x : TamePresentation.Carrier q)) ∈ (J : Subgroup (TamePresentation.Carrier q))
        rw [show π (s (x : TamePresentation.Carrier q)) = (x : TamePresentation.Carrier q) from
          DFunLike.congr_fun hs x.1]
        exact x.2), (s.continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  have hi (g : TamePresentation.Carrier q)
      (x : (J : Subgroup (TamePresentation.Carrier q))) :
      i (MulAut.conjNormal g x) = MulAut.conjNormal (s g) (i x) := by
    apply Subtype.ext
    change s (g * (x : TamePresentation.Carrier q) * g⁻¹) = s g * s x.1 * (s g)⁻¹
    rw [map_mul, map_mul, map_inv]
  refine ⟨i a, d.comp j, congrArg s ha, ?_, ?_, ?_, ?_⟩
  · change d (j (i a)) = Multiplicative.ofAdd (1 : ZHat)
    have hji : j (i a) = a := Subtype.ext (DFunLike.congr_fun hs a.1)
    rw [hji, hda]
  · intro x hx
    change d (j x) = 1
    rw [show j x = 1 from Subtype.ext (MonoidHom.mem_ker.mp hx), map_one]
  · intro g x
    have h : j (MulAut.conjNormal g x) = MulAut.conjNormal (π g) (j x) := by
      apply Subtype.ext
      change π (g * (x : G) * g⁻¹) = π g * π (x : G) * (π g)⁻¹
      rw [map_mul, map_mul, map_inv]
    change d (j (MulAut.conjNormal g x)) = d (j x)
    rw [h, hdinv]
  · intro t c
    rw [← hi]
    have hAnn (x : Multiplicative (ZMod (n : ℕ))) : x ^ q ^ r = 1 := by
      have hx : x ^ (n : ℕ) = 1 := by
        apply Multiplicative.toAdd.injective
        exact ZModModule.char_nsmul_eq_zero (n := (n : ℕ)) x.toAdd
      obtain ⟨k, hk⟩ := hDiv
      rw [hk, pow_mul, hx, one_pow]
    exact tameCharacter_conjNormal_eq q J (c.comp i) r hAnn t a

section IntegralPlane

open ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

/-- The same marked Frobenius and integral degree split the evaluation plane
at every positive coefficient dividing a power of the tame residue cardinality.
The unramified character is the reduction of the displayed original degree map,
and the orthogonal projection uses the supplied pairing without changing it. -/
theorem exists_markedPlane_projection (q : ℕ) (n : ℕ+) (r : ℕ)
    (hDiv : (n : ℕ) ∣ q ^ r) {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (π : G →ₜ* TamePresentation.Carrier q) (s : TamePresentation.Carrier q →ₜ* G)
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    {M : ℕ} (hM : 0 < M) (m : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier q))
    (hJ : (J : Subgroup (TamePresentation.Carrier q)) = TamePresentation.stageKernel q M m) :
    let Γ := (markedPreimage π J : Subgroup G)
    let H := ContinuousH1ZMod (p := (n : ℕ)) (G := Γ)
    ∀ b : H ≃ₗ[ZMod (n : ℕ)] (H →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ)),
      (∀ c, b c c = 0) →
      ∃ (a : Γ) (d : Additive Γ →ₜ+ ZHat),
        (a : G) = s (TamePresentation.sigma q ^ TamePresentation.frobeniusPeriod M m) ∧
        d (Additive.ofMul a) = 1 ∧
        (∀ x : Γ, (x : G) ∈ π.toMonoidHom.ker → d (Additive.ofMul x) = 0) ∧
        (∀ (g : G) (x : Γ), d (Additive.ofMul (MulAut.conjNormal g x)) =
          d (Additive.ofMul x)) ∧
        (∀ (t : TamePresentation.Carrier q) (c : H),
          c (Additive.ofMul (MulAut.conjNormal (s t) a)) = c (Additive.ofMul a)) ∧
        let ν : H := (zHatReduction (n : ℕ) n.pos).comp d
        ∃ w : H,
          (∀ c : H, b w c = c (Additive.ofMul a)) ∧
          b w ν = 1 ∧ w (Additive.ofMul a) = 0 ∧
          let A := (b w).ker ⊓ (b.toLinearMap.flip ν).ker
          ∃ P : H →ₗ[ZMod (n : ℕ)] A,
            (∀ c : H, (P c : H) = c - c (Additive.ofMul a) • ν - b c ν • w) ∧
            ∀ c : A, P c = c := by
  intro Γ H b hb
  obtain ⟨a, d, ha, hda, hKer, hInv, hEval⟩ :=
    exists_markedUnramifiedCoordinates q n r hDiv π s hs hM m J hJ
  let d₀ : Additive Γ →ₜ+ ZHat := ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
  refine ⟨a, d₀, ha, congrArg Multiplicative.toAdd hda,
    fun x hx => congrArg Multiplicative.toAdd (hKer x hx),
    fun g x => congrArg Multiplicative.toAdd (hInv g x), ?_, ?_⟩
  · intro t c
    exact congrArg Multiplicative.toAdd (hEval t (characterOfH1 c))
  · intro ν
    have hνa : ν (Additive.ofMul a) = 1 := by
      change zHatReduction (n : ℕ) n.pos (d a).toAdd = 1
      rw [hda]
      rfl
    let ev : H →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ) :=
      AddMonoidHom.toZModLinearMap (n : ℕ)
        { toFun := fun c => c (Additive.ofMul a)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
    let w := b.symm ev
    have hw (c : H) : b w c = c (Additive.ofMul a) :=
      DFunLike.congr_fun (b.apply_symm_apply ev) c
    let ℓ := b w
    let B := b.toLinearMap.flip ν
    have hℓν : ℓ ν = 1 := (hw ν).trans hνa
    have hℓw : ℓ w = 0 := hb w
    have hBν : B ν = 0 := hb ν
    have hBw : B w = 1 := hℓν
    let A := ℓ.ker ⊓ B.ker
    let P₀ : H →ₗ[ZMod (n : ℕ)] H := LinearMap.id - ℓ.smulRight ν - B.smulRight w
    have hP₀ (c : H) : P₀ c ∈ A := by
      constructor
      · change ℓ (c - ℓ c • ν - B c • w) = 0
        simp only [map_sub, map_smul, hℓν, hℓw, smul_eq_mul, mul_one, mul_zero, sub_self]
      · change B (c - ℓ c • ν - B c • w) = 0
        simp only [map_sub, map_smul, hBν, hBw, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
    let P := P₀.codRestrict A hP₀
    refine ⟨w, hw, hℓν, (hw w).symm.trans hℓw, P, ?_, ?_⟩
    · intro c
      change c - ℓ c • ν - B c • w = c - c (Additive.ofMul a) • ν - b c ν • w
      rw [show ℓ c = c (Additive.ofMul a) from hw c]
      rfl
    · intro c
      apply Subtype.ext
      change (c : H) - ℓ c • ν - B c • w = c
      have hℓ : ℓ (c : H) = 0 := c.2.1
      have hB : B (c : H) = 0 := c.2.2
      calc
        (c : H) - ℓ c • ν - B c • w =
            (c : H) - (0 : ZMod (n : ℕ)) • ν - (0 : ZMod (n : ℕ)) • w :=
          congrArg₂ (fun x y : ZMod (n : ℕ) => (c : H) - x • ν - y • w) hℓ hB
        _ = c := by simp only [zero_smul, sub_zero]

end IntegralPlane

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])

/-- The actual tame Frobenius power in an arithmetic factorial preimage defines an invariant
evaluation on mod-`p` characters. The normalized unramified degree is one there, vanishes on
original wild inertia, and is invariant under all ambient conjugation. -/
theorem exists_padic_markedUnramifiedCoordinates
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (e : TamePresentation.Carrier p ≃ₜ* PadicTameQuotient p Q)
    (s : TamePresentation.Carrier p →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id (TamePresentation.Carrier p))
    {M : ℕ} (hM : 0 < M) (m : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    (hJ : (J : Subgroup (TamePresentation.Carrier p)) = TamePresentation.stageKernel p M m) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let Γ := (markedPreimage π J : Subgroup Gp)
    ∃ (a : Γ) (d : Γ →ₜ* ZHatMul),
      (a : Gp) = s (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m) ∧
      d a = Multiplicative.ofAdd (1 : ZHat) ∧
      (∀ x : Γ, (x : Gp) ∈ padicWildSubgroup p Q → d x = 1) ∧
      (∀ (g : Gp) (x : Γ), d (MulAut.conjNormal g x) = d x) ∧
      ∀ (t : TamePresentation.Carrier p) (c : Γ →ₜ* Multiplicative (ZMod p)),
        c (MulAut.conjNormal (s t) a) = c a := by
  intro π Γ
  obtain ⟨a, d, ha, hda, hKer, hInv, hEval⟩ :=
    exists_markedUnramifiedCoordinates p ⟨p, (Fact.out : p.Prime).pos⟩ 1
      (by
        change p ∣ p ^ 1
        rw [pow_one]) π s hs hM m J hJ
  refine ⟨a, d, ha, hda, ?_, hInv, hEval⟩
  intro x hx
  apply hKer x
  apply MonoidHom.mem_ker.mpr
  change e.symm (padicTameProjection p Q (x : Gp)) = 1
  rw [show padicTameProjection p Q (x : Gp) = 1 from (QuotientGroup.eq_one_iff _).mpr hx,
    map_one]

section PerfectPairing

open ClassFieldTower.ProP

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

/-- A perfect alternating pairing on the characters of the actual factorial preimage
selects the unramified plane and its orthogonal projection. The second plane generator
represents evaluation at the actual marked Frobenius power. -/
theorem exists_padic_markedPlane_projection
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (e : TamePresentation.Carrier p ≃ₜ* PadicTameQuotient p Q)
    (s : TamePresentation.Carrier p →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id (TamePresentation.Carrier p))
    {M : ℕ} (hM : 0 < M) (m : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    (hJ : (J : Subgroup (TamePresentation.Carrier p)) = TamePresentation.stageKernel p M m) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let Γ := (markedPreimage π J : Subgroup Gp)
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    ∀ b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p), (∀ c, b c c = 0) →
      ∃ (a : Γ) (ν w : H),
        (a : Gp) = s (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m) ∧
        ν (Additive.ofMul a) = 1 ∧
        (∀ x : Γ, (x : Gp) ∈ padicWildSubgroup p Q → ν (Additive.ofMul x) = 0) ∧
        (∀ c : H, b w c = c (Additive.ofMul a)) ∧
        b w ν = 1 ∧ w (Additive.ofMul a) = 0 ∧
        let A := (b w).ker ⊓ (b.toLinearMap.flip ν).ker
        ∃ P : H →ₗ[ZMod p] A,
          (∀ c : H, (P c : H) = c - c (Additive.ofMul a) • ν - b c ν • w) ∧
          ∀ c : A, P c = c := by
  intro π Γ H b hb
  have hp : p.Prime := Fact.out
  obtain ⟨a, d, ha, hda, hKer, _, _, hPlane⟩ :=
    exists_markedPlane_projection p ⟨p, hp.pos⟩ 1
      (by
        change p ∣ p ^ 1
        rw [pow_one]) π s hs hM m J hJ b hb
  let ν : H := (zHatReduction p hp.pos).comp d
  obtain ⟨w, hw, hων, hwa, P, hP, hPid⟩ := hPlane
  refine ⟨a, ν, w, ha, ?_, ?_, hw, hων, hwa, P, hP, hPid⟩
  · change zHatReduction p hp.pos (d (Additive.ofMul a)) = 1
    rw [hda]
    rfl
  · intro x hx
    have hxKer : (x : Gp) ∈ π.toMonoidHom.ker := by
      apply MonoidHom.mem_ker.mpr
      change e.symm (padicTameProjection p Q (x : Gp)) = 1
      rw [show padicTameProjection p Q (x : Gp) = 1 from (QuotientGroup.eq_one_iff _).mpr hx,
        map_one]
    change zHatReduction p hp.pos (d (Additive.ofMul x)) = 0
    rw [hKer x hxKer, map_zero]

end PerfectPairing

end JannsenWingberg.Arithmetic

end
