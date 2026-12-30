/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelScalarQuotient
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterExistence
public import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicCharacter
import Mathlib.LinearAlgebra.Prod

/-! # The concrete wild scalar and regular coordinates of the model quotient -/

public section

noncomputable section

namespace JannsenWingberg.Model

open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

local notation "R₂" => ZMod (p ^ 2)

local instance regularPrimeSquareModule : Module (ZMod (p ^ 2)) (ZMod p) :=
  Module.compHom (ZMod p) (modPSquareReduction p)

/-- The exponent-two scalar line and the exponent-one regular module. -/
abbrev ScalarRegularCoefficients (Δ : Type*) := R₂ × (Δ → ZMod p)

variable {Δ S : Type*} [Group Δ] [Group S]

/-- The action on the scalar coordinate is cyclotomic and that on the regular
coordinate is right translation. Both are pulled back from the original tame stage. -/
@[expose] def scalarRegularAction (q : S →* Δ) (β : Δ →* R₂ˣ) :
    S →* ScalarRegularCoefficients p Δ ≃ₗ[R₂] ScalarRegularCoefficients p Δ where
  toFun t := (LinearEquiv.smulOfUnit (M := R₂) (β (q t))).prodCongr
    (LinearEquiv.funCongrLeft R₂ (ZMod p) (Equiv.mulRight (q t)))
  map_one' := by
    apply LinearEquiv.ext
    intro a
    apply Prod.ext
    · change (β (q 1) : R₂) * a.1 = a.1
      rw [map_one, map_one, Units.val_one, one_mul]
    · funext i
      change a.2 (i * q 1) = a.2 i
      rw [map_one, mul_one]
  map_mul' t u := by
    apply LinearEquiv.ext
    intro a
    apply Prod.ext
    · change (β (q (t * u)) : R₂) * a.1 = (β (q t) : R₂) * ((β (q u) : R₂) * a.1)
      rw [map_mul, map_mul, Units.val_mul, mul_assoc]
    · funext i
      change a.2 (i * q (t * u)) = a.2 (i * q t * q u)
      rw [map_mul, mul_assoc]

/-- The scalar regular semidirect target before forgetting the extended tame degree. -/
abbrev ScalarRegularTarget (q : S →* Δ) (β : Δ →* R₂ˣ) :=
  Multiplicative (ScalarRegularCoefficients p Δ) ⋊[multiplicativeLinearAction
    (scalarRegularAction p q β)] S

/-- The vector of the distinguished regular coordinate. -/
@[expose] def regularVector (i : Δ) : ScalarRegularCoefficients p Δ := by
  classical
  exact (0, Pi.single i 1)

private theorem surjective_of_scalarRegular_coordinates {X : Type*} [Group X] [Finite Δ]
    (q : S →* Δ) (hq : Function.Surjective q) (β : Δ →* R₂ˣ) (a : R₂ˣ)
    (Φ : X →* ScalarRegularTarget p q β)
    (ht : ∀ t : S, SemidirectProduct.inr t ∈ Φ.range)
    (h₀ : SemidirectProduct.inl (Multiplicative.ofAdd ((a : R₂), 0)) ∈ Φ.range)
    (h₁ : SemidirectProduct.inl (Multiplicative.ofAdd (regularVector p (1 : Δ))) ∈ Φ.range) :
    Function.Surjective Φ := by
  classical
  let B := ScalarRegularCoefficients p Δ
  let E := ScalarRegularTarget p q β
  let ρ := scalarRegularAction p q β
  let U : AddSubgroup B :=
    (Φ.range.comap (SemidirectProduct.inl : Multiplicative B →* E)).toAddSubgroup
  have hScalar (b : R₂) : (b, 0) ∈ U := by
    have hs : ((a : R₂), 0) ∈ U := h₀
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (b * (↑a⁻¹ : R₂))
    have hmul : (m : R₂) * (a : R₂) = b := by
      rw [hm, mul_assoc, Units.inv_mul, mul_one]
    have heq : m • ((a : R₂), (0 : Δ → ZMod p)) = ((b : R₂), 0) := by
      apply Prod.ext
      · change m • (a : R₂) = b
        rw [zsmul_eq_mul, hmul]
      · change m • (0 : Δ → ZMod p) = 0
        rw [zsmul_zero]
    exact heq ▸ U.zsmul_mem hs m
  have hRegular (i : Δ) : regularVector p i ∈ U := by
    obtain ⟨t, hti⟩ := hq i⁻¹
    have hrot : ρ t (regularVector p (1 : Δ)) = regularVector p i := by
      apply Prod.ext
      · change (β (q t) : R₂) * 0 = 0
        rw [mul_zero]
      · funext j
        change Pi.single (M := fun _ : Δ => ZMod p) 1 1 (j * q t) =
          Pi.single (M := fun _ : Δ => ZMod p) i 1 j
        rw [hti]
        by_cases hji : j = i
        · subst j
          rw [mul_inv_cancel, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (fun h => hji (mul_inv_eq_one.mp h)), Pi.single_eq_of_ne hji]
    change (SemidirectProduct.inl (Multiplicative.ofAdd (regularVector p i)) : E) ∈ Φ.range
    rw [← hrot]
    have hv := (Φ.range.mul_mem (Φ.range.mul_mem (ht t) h₁) (Φ.range.inv_mem (ht t)))
    rw [← map_inv, ← SemidirectProduct.inl_aut] at hv
    exact hv
  let : Fintype Δ := Fintype.ofFinite Δ
  have hFunction (b : Δ → ZMod p) : (0, b) ∈ U := by
    have hsum : (∑ i : Δ, (b i).val • regularVector p i) = (0, b) := by
      apply Prod.ext
      · have hf := map_sum (AddMonoidHom.fst R₂ (Δ → ZMod p))
          (fun i : Δ => (b i).val • regularVector p i) Finset.univ
        change (AddMonoidHom.fst R₂ (Δ → ZMod p))
          (∑ i : Δ, (b i).val • regularVector p i) = 0
        rw [hf]
        exact Finset.sum_eq_zero (fun i _ => nsmul_zero (b i).val)
      · funext j
        let ev : B →+ ZMod p := (Pi.evalAddMonoidHom (fun _ : Δ => ZMod p) j).comp
          (AddMonoidHom.snd R₂ (Δ → ZMod p))
        change ev (∑ i : Δ, (b i).val • regularVector p i) = b j
        rw [map_sum, Finset.sum_eq_single j]
        · change (b j).val • Pi.single (M := fun _ : Δ => ZMod p) j 1 j = b j
          rw [Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
        · intro i _ hij
          change (b i).val • Pi.single (M := fun _ : Δ => ZMod p) i 1 j = 0
          rw [Pi.single_eq_of_ne hij.symm, nsmul_zero]
        · intro h
          exact (h (Finset.mem_univ j)).elim
    exact hsum ▸ U.sum_mem (fun i _ => U.nsmul_mem (hRegular i) (b i).val)
  intro x
  have hLeft : x.left.toAdd ∈ U := by
    have ha := U.add_mem (hScalar x.left.toAdd.1) (hFunction x.left.toAdd.2)
    have heq : (x.left.toAdd.1, (0 : Δ → ZMod p)) + (0, x.left.toAdd.2) = x.left.toAdd :=
      Prod.ext (add_zero _) (zero_add _)
    exact heq ▸ ha
  have hMem := Φ.range.mul_mem (show (SemidirectProduct.inl x.left : E) ∈ Φ.range from hLeft)
    (ht x.right)
  rw [SemidirectProduct.inl_left_mul_inr_right] at hMem
  exact hMem

/-- The actual model maps onto the concrete exponent-two scalar and exponent-one
regular semidirect target. The original tame section and the two wild vectors are marked. -/
theorem exists_surjective_scalarRegularTarget (hp : 2 < p) (h : ℤ_[p]ˣ)
    [Finite Δ] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (κ : TamePresentation.Carrier p →ₜ* S) (hκ : Function.Surjective κ)
    (q : S →* Δ) (hq : Function.Surjective q) (β : Δ →* R₂ˣ) (a : R₂ˣ)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e)
    (heτ : κ (TamePresentation.tau p) ^ e = 1) (heχ : h ^ e = 1)
    (hm : h ^ (p - 1) = 1)
    (hσ : β (q (κ (TamePresentation.sigma p))) = 1)
    (hτ : β (q (κ (TamePresentation.tau p))) = Units.map (PadicInt.toZModPow 2).toMonoidHom h) :
    let E := ScalarRegularTarget p q β
    letI : TopologicalSpace E := ⊥
    ∃ Φ : Carrier p h →ₜ* E, Function.Surjective Φ ∧
      (∀ t : TamePresentation.Carrier p, Φ (tameSection p h t) = SemidirectProduct.inr (κ t)) ∧
      Φ (generator p h .wildZero) = SemidirectProduct.inl (Multiplicative.ofAdd ((a : R₂), 0)) ∧
      Φ (generator p h .wildOne) =
        SemidirectProduct.inl (Multiplicative.ofAdd (regularVector p (1 : Δ))) ∧
      ∀ x : Carrier p h, (Φ x).right = κ (tameProjection p h x) := by
  let B := ScalarRegularCoefficients p Δ
  let ρ := scalarRegularAction p q β
  let : TopologicalSpace (Multiplicative B ⋊[multiplicativeLinearAction ρ] S) := ⊥
  let b₀ : B := ((a : R₂), 0)
  let b₁ : B := regularVector p 1
  have hs₀ : ρ (κ (TamePresentation.sigma p)) b₀ = b₀ := by
    apply Prod.ext
    · change (β (q (κ (TamePresentation.sigma p))) : R₂) * (a : R₂) = a
      rw [hσ, Units.val_one, one_mul]
    · rfl
  have ht₀ : ρ (κ (TamePresentation.tau p)) b₀ = PadicInt.toZModPow 2 (h : ℤ_[p]) • b₀ := by
    apply Prod.ext
    · change (β (q (κ (TamePresentation.tau p))) : R₂) * (a : R₂) =
        PadicInt.toZModPow 2 (h : ℤ_[p]) * (a : R₂)
      rw [hτ]
      rfl
    · funext i
      change (0 : ZMod p) = modPSquareReduction p (PadicInt.toZModPow 2 (h : ℤ_[p])) * 0
      rw [mul_zero]
  have h₁ : p • b₁ = 0 := by
    apply Prod.ext
    · exact nsmul_zero p
    · funext i
      exact ZModModule.char_nsmul_eq_zero (n := p) (b₁.2 i)
  obtain ⟨Φ, hSec, hZero, hOne, hRight⟩ :=
    exists_scalarQuotientHom p hp h κ ρ b₀ b₁ e he hpe heτ heχ hm hs₀ ht₀ h₁
  have hs (t : S) : SemidirectProduct.inr t ∈ Φ.toMonoidHom.range := by
    obtain ⟨s, rfl⟩ := hκ t
    exact ⟨tameSection p h s, hSec s⟩
  have hSurj := surjective_of_scalarRegular_coordinates p q hq β a Φ.toMonoidHom hs
    ⟨generator p h .wildZero, hZero⟩ ⟨generator p h .wildOne, hOne⟩
  exact ⟨Φ, hSurj, hSec, hZero, hOne, hRight⟩

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open scoped BigOperators

/-- The actual wild kernel maps onto the scalar coordinate at any depth and all
regular coordinates at the relator depth. The original generators and tame action
are retained, and surjectivity follows from their scalar and regular basis values. -/
theorem exists_surjective_scalarRegularWildCoordinates
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (hκ : Function.Surjective κ)
    (χ : Δ →* (ZMod (p ^ depth))ˣ) (χk : Δ →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ depth)) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ depth)) ^ j)
    (hχkσ : (χk (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχkτ : χk (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβk : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χk (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j) :
    let : DecidableEq (Fin n × Δ) := Classical.typeDecidableEq _
    let P := (tameProjection p f n depth g β a b hf).toMonoidHom.ker
    ∃ (u : P →ₜ* Multiplicative
        (ZMod (p ^ k) × ((Fin n × Δ) → ZMod (p ^ depth))))
      (x : Fin (n + 1) → P),
      Function.Surjective u ∧
      (∀ i, (x i).val = generator p f n depth g β a b (.inr i)) ∧
      (u (x 0)).toAdd = (1, 0) ∧
      (∀ i : Fin n, (u (x i.succ)).toAdd = (0, Pi.single (i, 1) 1)) ∧
      ∀ (t : TamePresentation.Carrier (p ^ f)) (y : P),
        (u (MulAut.conjNormal (tameSection p f n depth g β a b t) y)).toAdd.1 =
          (χk (κ t) : ZMod (p ^ k)) * (u y).toAdd.1 ∧
        ∀ j : Fin n × Δ,
          (u (MulAut.conjNormal (tameSection p f n depth g β a b t) y)).toAdd.2 j =
            (u y).toAdd.2 (j.1, j.2 * κ t) := by
  classical
  intro instDecidable P
  let R := ZMod (p ^ depth)
  let Rk := ZMod (p ^ k)
  let B := Rk × ((Fin n × Δ) → R)
  let π := tameProjection p f n depth g β a b hf
  let sectionT := tameSection p f n depth g β a b
  let K := (κ.comp π).toMonoidHom.ker
  obtain ⟨c, xc, hxc, hc0, hcRegular, hcCov, _⟩ :=
    exists_cofinal_cyclotomic_character_mod_pow p hp f n depth k hf
      g β a b κ χk hχkσ hχkτ hβk
  let v (j i : Fin n) (δ : Δ) : R := if j = i ∧ δ = 1 then 1 else 0
  choose ψ xψ hxψ hψCov hψ0 hψRegular using fun j : Fin n =>
    exists_equivariant_integral_wild_character p hp f n depth hf
      g β a b κ hκ χ hχσ hχτ hβ 0 (v j)
  have hPK : P ≤ K := by
    intro y hy
    apply MonoidHom.mem_ker.mpr
    change κ (π y) = 1
    rw [show π y = 1 from MonoidHom.mem_ker.mp hy, map_one]
  let inclusion : P →ₜ* K :=
    ⟨Subgroup.inclusion hPK, continuous_subtypeVal.subtype_mk _⟩
  let x (i : Fin (n + 1)) : P := ⟨generator p f n depth g β a b (.inr i),
    MonoidHom.mem_ker.mpr (tameProjection_wild p f n depth g β a b hf i)⟩
  have hxcSame (i : Fin (n + 1)) : inclusion (x i) = xc i :=
    Subtype.ext (hxc i).symm
  have hxψSame (j : Fin n) (i : Fin (n + 1)) : x i = xψ j i :=
    Subtype.ext (hxψ j i).symm
  let u : P →ₜ* Multiplicative B :=
    { toFun := fun y => Multiplicative.ofAdd
        ((c (inclusion y)).toAdd, fun j => (ψ j.1 y j.2).toAdd)
      continuous_toFun := by
        change Continuous (fun y : P =>
          ((c (inclusion y)).toAdd, fun j : Fin n × Δ => (ψ j.1 y j.2).toAdd))
        exact (c.continuous_toFun.comp inclusion.continuous_toFun).prodMk
          (continuous_pi (fun j => (continuous_apply j.2).comp (ψ j.1).continuous_toFun))
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change (c (inclusion 1)).toAdd = 0
          rw [map_one, map_one]
          rfl
        · funext j
          change (ψ j.1 1 j.2).toAdd = 0
          rw [map_one]
          rfl
      map_mul' y z := by
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change (c (inclusion (y * z))).toAdd =
            (c (inclusion y)).toAdd + (c (inclusion z)).toAdd
          rw [map_mul, map_mul]
          rfl
        · funext j
          change (ψ j.1 (y * z) j.2).toAdd =
            (ψ j.1 y j.2).toAdd + (ψ j.1 z j.2).toAdd
          rw [map_mul]
          rfl }
  have h0 : (u (x 0)).toAdd = (1, 0) := by
    apply Prod.ext
    · change (c (inclusion (x 0))).toAdd = 1
      rw [hxcSame]
      exact hc0
    · funext j
      change (ψ j.1 (x 0) j.2).toAdd = 0
      rw [hxψSame j.1, hψ0]
      exact zero_mul _
  have hRegular (i : Fin n) : (u (x i.succ)).toAdd = (0, Pi.single (i, 1) 1) := by
    apply Prod.ext
    · change (c (inclusion (x i.succ))).toAdd = 0
      rw [hxcSame]
      exact hcRegular i
    · funext j
      change (ψ j.1 (x i.succ) j.2).toAdd = Pi.single (M := fun _ : Fin n × Δ => R) (i, 1) 1 j
      rw [hxψSame j.1, hψRegular]
      change (if j.1 = i ∧ j.2 = 1 then (1 : R) else 0) =
        Pi.single (M := fun _ : Fin n × Δ => R) (i, 1) 1 j
      by_cases hj : j = (i, 1)
      · subst j
        rw [ite_eq_left ⟨rfl, rfl⟩, Pi.single_eq_same]
      · have hn : ¬ (j.1 = i ∧ j.2 = 1) := fun h => hj (Prod.ext h.1 h.2)
        rw [ite_eq_right hn, Pi.single_eq_of_ne hj]
  have hCov (t : TamePresentation.Carrier (p ^ f)) (y : P) :
      (u (MulAut.conjNormal (sectionT t) y)).toAdd.1 =
        (χk (κ t) : Rk) * (u y).toAdd.1 ∧
      ∀ j : Fin n × Δ, (u (MulAut.conjNormal (sectionT t) y)).toAdd.2 j =
        (u y).toAdd.2 (j.1, j.2 * κ t) := by
    constructor
    · change (c (inclusion (MulAut.conjNormal (sectionT t) y))).toAdd =
        (χk (κ t) : Rk) * (c (inclusion y)).toAdd
      have hSame : inclusion (MulAut.conjNormal (sectionT t) y) =
          MulAut.conjNormal (sectionT t) (inclusion y) := Subtype.ext rfl
      rw [hSame]
      exact hcCov t (inclusion y)
    · intro j
      exact congrArg Multiplicative.toAdd (hψCov j.1 t y j.2)
  let U : AddSubgroup B := u.toMonoidHom.range.toAddSubgroup
  have h0Mem : ((1 : Rk), (0 : (Fin n × Δ) → R)) ∈ U := by
    exact ⟨x 0, congrArg Multiplicative.ofAdd h0⟩
  have hScalar (r : Rk) : (r, (0 : (Fin n × Δ) → R)) ∈ U := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective r
    have heq : m • ((1 : Rk), (0 : (Fin n × Δ) → R)) = (r, 0) := by
      apply Prod.ext
      · change m • (1 : Rk) = r
        rw [zsmul_one, hm]
      · exact zsmul_zero _
    exact heq ▸ U.zsmul_mem h0Mem m
  have hBasis (i : Fin n) (δ : Δ) :
      ((0 : Rk), Pi.single (i, δ) (1 : R)) ∈ U := by
    obtain ⟨t, ht⟩ := hκ δ⁻¹
    let y := MulAut.conjNormal (sectionT t) (x i.succ)
    have heq : (u y).toAdd = (0, Pi.single (i, δ) 1) := by
      apply Prod.ext
      · exact ((hCov t (x i.succ)).1.trans
          (congrArg ((χk (κ t) : Rk) * ·) (congrArg Prod.fst (hRegular i)))).trans
            (mul_zero _)
      · funext j
        rw [(hCov t (x i.succ)).2 j]
        change (u (x i.succ)).toAdd.2 (j.1, j.2 * κ t) =
          Pi.single (M := fun _ : Fin n × Δ => R) (i, δ) 1 j
        rw [hRegular, ht]
        change Pi.single (M := fun _ : Fin n × Δ => R) (i, 1) 1
          (j.1, j.2 * δ⁻¹) = Pi.single (M := fun _ : Fin n × Δ => R) (i, δ) 1 j
        by_cases hj : j = (i, δ)
        · subst j
          rw [mul_inv_cancel, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : (j.1, j.2 * δ⁻¹) ≠ (i, 1) := by
            intro h
            have hfst := congrArg Prod.fst h
            have hsnd := congrArg Prod.snd h
            exact hj (Prod.ext hfst (mul_inv_eq_one.mp hsnd))
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
    exact ⟨y, congrArg Multiplicative.ofAdd heq⟩
  let : Fintype Δ := Fintype.ofFinite Δ
  have hFunction (w : (Fin n × Δ) → R) : ((0 : Rk), w) ∈ U := by
    have hSum : (∑ j : Fin n × Δ, (w j).val •
        ((0 : Rk), Pi.single j (1 : R))) = (0, w) := by
      apply Prod.ext
      · change (AddMonoidHom.fst Rk ((Fin n × Δ) → R))
          (∑ j : Fin n × Δ, (w j).val • ((0 : Rk), Pi.single j (1 : R))) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero (fun j _ => nsmul_zero (w j).val)
      · funext j
        let ev : B →+ R := (Pi.evalAddMonoidHom (fun _ : Fin n × Δ => R) j).comp
          (AddMonoidHom.snd Rk ((Fin n × Δ) → R))
        change ev (∑ i : Fin n × Δ, (w i).val • ((0 : Rk), Pi.single i (1 : R))) = w j
        rw [map_sum, Finset.sum_eq_single j]
        · change (w j).val • Pi.single (M := fun _ : Fin n × Δ => R) j 1 j = w j
          rw [Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
        · intro i _ hij
          change (w i).val • Pi.single (M := fun _ : Fin n × Δ => R) i 1 j = 0
          rw [Pi.single_eq_of_ne hij.symm, nsmul_zero]
        · intro h
          exact (h (Finset.mem_univ j)).elim
    exact hSum ▸ U.sum_mem (fun j _ => U.nsmul_mem (hBasis j.1 j.2) (w j).val)
  have hSurj : Function.Surjective u := by
    intro z
    have hz : z.toAdd ∈ U := by
      have hs := U.add_mem (hScalar z.toAdd.1) (hFunction z.toAdd.2)
      have heq : (z.toAdd.1, (0 : (Fin n × Δ) → R)) + (0, z.toAdd.2) = z.toAdd :=
        Prod.ext (add_zero _) (zero_add _)
      exact heq ▸ hs
    exact hz
  exact ⟨u, x, hSurj, fun _ => rfl, h0, hRegular, hCov⟩

end JannsenWingberg.FiniteExtensionModel
