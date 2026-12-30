/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.HeisenbergCup
public import Nyll.JannsenWingberg.Cohomology.IntegralCocycleSplitting
public import Nyll.JannsenWingberg.Cohomology.TameCupEvaluation
public import Nyll.JannsenWingberg.Cohomology.TameCupLift
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
import Mathlib.GroupTheory.Commutator.Basic

/-! # Mixed tame and regular cups for the full model -/

public section

open ProCGroups ProCGroups.Presentations ProCGroups.WreathProducts

namespace JannsenWingberg

private theorem heisenberg_commute_of_first_eq_zero
    {R : Type*} [CommRing R] {half : R} (x y : Heisenberg half)
    (hx : x.first = 0) (hy : y.first = 0) : Commute x y := by
  change x * y = y * x
  apply Heisenberg.ext
  · exact add_comm x.first y.first
  · exact add_comm x.second y.second
  · change x.central + y.central + half * (x.first * y.second - x.second * y.first) =
      y.central + x.central + half * (y.first * x.second - y.second * x.first)
    simp only [hx, hy, zero_mul, mul_zero, sub_self, add_zero]
    exact add_comm x.central y.central

end JannsenWingberg

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime]

local notation "R[" p "]" => ZMod (p ^ 1)
local notation "W[" A ", " Δ ", " T "]" => PermutationalWreathProduct A Δ T

variable {T Δ : Type*} [Group T] [MulAction T Δ] [Finite T] [Finite Δ]
variable {half : R[p]}
variable [TopologicalSpace W[Heisenberg half, Δ, T]] [DiscreteTopology W[Heisenberg half, Δ, T]]

/-- With the cyclotomic wild generator killed, the wild relator is trivial when the
remaining wild generator lies on the second vector axis of a finite determinant lift.
The tame generators may carry a nonzero first coordinate. -/
theorem wildRelator_eq_one_of_secondAxis [Finite (W[Heisenberg half, Δ, T])]
    (hp : 2 < p) (h : ℤ_[p]ˣ)
    (s : TamePresentation.Carrier p →ₜ* W[Heisenberg half, Δ, T])
    (b : Δ → R[p]) :
    wildRelator p h (s (TamePresentation.sigma p)) (s (TamePresentation.tau p)) 1
      (SemidirectProduct.inl (fun z => ⟨0, b z, 0⟩)) = 1 := by
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let E := W[Multiplicative (R[p]), Δ, T]
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let first : Heisenberg half →* Multiplicative (R[p]) :=
    { toFun := fun w => Multiplicative.ofAdd w.first
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F : W[Heisenberg half, Δ, T] →ₜ* E :=
    ⟨permutationalWreathProductMapLeft first, continuous_of_discreteTopology⟩
  let σ := s (TamePresentation.sigma p)
  let τ := s (TamePresentation.tau p)
  let x : W[Heisenberg half, Δ, T] := SemidirectProduct.inl (fun z => ⟨0, b z, 0⟩)
  let y := wildAuxiliary p h σ τ x
  have hTame : F σ * F τ * (F σ)⁻¹ = (F τ) ^ p := by
    change (F.comp s) (TamePresentation.sigma p) * (F.comp s) (TamePresentation.tau p) *
      ((F.comp s) (TamePresentation.sigma p))⁻¹ =
      ((F.comp s) (TamePresentation.tau p)) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hAngle : angleWord p h 1 τ = 1 := by
    have ht := congrArg s (wildRelator_tame p h)
    simpa only [wildRelator_one_one, map_angleWord, map_one, τ] using ht
  have hFx : F x = 1 := rfl
  have hFy : F y = 1 := by
    change F (wildAuxiliary p h σ τ x) = 1
    rw [map_wildAuxiliary, hFx]
    exact wildAuxiliary_one_of_tame_relation p hp h (F σ) (F τ) hTame
  have hYRight : y.right = 1 := congrArg SemidirectProduct.right hFy
  have hYFirst (z : Δ) : (y.left z).first = 0 :=
    congrArg (fun w : E => (w.left z).toAdd) hFy
  have hY : y = (SemidirectProduct.inl y.left : W[Heisenberg half, Δ, T]) :=
    SemidirectProduct.ext rfl hYRight
  have hxPow : x ^ (p ^ 1) = 1 := by
    change (SemidirectProduct.inl (fun z => ⟨0, b z, 0⟩) : W[Heisenberg half, Δ, T]) ^ _ = 1
    rw [← map_pow]
    have hpower : (fun z => (⟨0, b z, 0⟩ : Heisenberg half)) ^ (p ^ 1) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    rw [hpower, map_one]
  have hxP : x ^ p = 1 := by simpa only [pow_one] using hxPow
  have hxy : x * y = y * x := by
    rw [hY]
    change SemidirectProduct.inl _ * SemidirectProduct.inl _ =
      (SemidirectProduct.inl _ : W[Heisenberg half, Δ, T]) * SemidirectProduct.inl _
    rw [← map_mul, ← map_mul]
    apply congrArg (SemidirectProduct.inl : (Δ → Heisenberg half) →* W[Heisenberg half, Δ, T])
    funext z
    change (⟨0, b z, 0⟩ : Heisenberg half) * y.left z = y.left z * ⟨0, b z, 0⟩
    exact (heisenberg_commute_of_first_eq_zero _ _ rfl (hYFirst z)).eq
  have hcomm : x * y * x⁻¹ * y⁻¹ = 1 := by
    rw [hxy, mul_assoc y x x⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  change wildRelator p h σ τ 1 x = 1
  simp only [wildRelator, one_mul, mul_one, mul_inv_cancel, inv_one, hAngle, hxP]
  exact hcomm

variable [TopologicalSpace T] [DiscreteTopology T]

/-- The lifted tame carry and an arbitrary regular second-axis function extend to the
actual model group. The first function of the lift is precisely its unramified carry. -/
theorem exists_modelLift_unramified_regular (hp : 2 < p) (h : ℤ_[p]ˣ)
    {f : ℕ} [NeZero (f * p ^ 1)]
    (q : TamePresentation.Carrier p →ₜ* T)
    (d : T →* Multiplicative (ZMod (f * p ^ 1))) (i : Δ → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f (p ^ 1) (d t).toAdd (i z))
    (b : Δ → R[p]) :
    ∃ Φ : Carrier p h →ₜ* W[Heisenberg half, Δ, T],
      Φ.comp (tameSection p h) = (unramifiedCarryWreathSection d i hi).comp q ∧
      Φ (generator p h .wildZero) = 1 ∧
      Φ (generator p h .wildOne) = SemidirectProduct.inl (fun z => ⟨0, b z, 0⟩) ∧
      (∀ x, (Φ x).right = q (tameProjection p h x)) ∧
      ∀ x z, ((Φ x).left z).first =
        unramifiedCarry f (p ^ 1) (d (q (tameProjection p h x))).toAdd (i z) := by
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let : Finite (W[Heisenberg half, Δ, T]) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let s : TamePresentation.Carrier p →ₜ* W[Heisenberg half, Δ, T] :=
    (unramifiedCarryWreathSection d i hi).comp q
  let B : Δ → Heisenberg half := fun z => ⟨0, b z, 0⟩
  obtain ⟨θ, hθs, hθ₀, hθ₁⟩ := exists_relativeFreeLift_unramifiedCarry p q d i hi 1 B
  have hθs' : θ.comp (relativeTameSection p) = s := hθs
  have hθσ : θ (relativeGenerator p .frobenius) = s (TamePresentation.sigma p) := by
    rw [← relativeTameSection_sigma]
    exact DFunLike.congr_fun hθs' (TamePresentation.sigma p)
  have hθτ : θ (relativeGenerator p .inertia) = s (TamePresentation.tau p) := by
    rw [← relativeTameSection_tau]
    exact DFunLike.congr_fun hθs' (TamePresentation.tau p)
  have hθ₀' : θ (relativeGenerator p .wildZero) = 1 :=
    hθ₀.trans (map_one (SemidirectProduct.inl : (Δ → Heisenberg half) →*
      W[Heisenberg half, Δ, T]))
  let π := fromRelativeFree p h
  have hker : π.toMonoidHom.ker ≤ θ.toMonoidHom.ker := by
    change (fromRelativeFree p h).toMonoidHom.ker ≤ _
    rw [fromRelativeFree_ker]
    apply closedNormalClosure_le_closed_normal (ProCGroups.ContinuousMonoidHom.isClosed_ker θ)
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    apply MonoidHom.mem_ker.mpr
    change θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) = 1
    have hr : θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
        wildRelator p h (θ (relativeGenerator p .frobenius)) (θ (relativeGenerator p .inertia))
          (θ (relativeGenerator p .wildZero)) (θ (relativeGenerator p .wildOne)) := by
      rw [freeWildRelator, map_wildRelator, map_wildRelator]
      rfl
    rw [hr, hθσ, hθτ, hθ₀', hθ₁]
    exact wildRelator_eq_one_of_secondAxis p hp h s b
  have hπ := fromRelativeFree_surjective p h
  let φ := π.toMonoidHom.liftOfSurjective hπ ⟨θ.toMonoidHom, hker⟩
  have hφ (x : RelativeFree p) : φ (π x) = θ x :=
    MonoidHom.liftOfRightInverse_comp_apply (f := π.toMonoidHom)
      (Function.surjInv hπ) (Function.rightInverse_surjInv hπ) ⟨θ.toMonoidHom, hker⟩ x
  have hπquot := Topology.IsQuotientMap.of_surjective_continuous hπ π.continuous_toFun
  let Φ : Carrier p h →ₜ* W[Heisenberg half, Δ, T] :=
    ⟨φ, hπquot.continuous_iff.2 (θ.continuous_toFun.congr fun x => (hφ x).symm)⟩
  have hmark (g : Generator) : Φ (generator p h g) = θ (relativeGenerator p g) :=
    hφ (relativeGenerator p g)
  have hSection : Φ.comp (tameSection p h) = s := by
    apply TamePresentation.hom_ext
    · change Φ (tameSection p h (TamePresentation.sigma p)) = _
      rw [tameSection_frobenius, hmark, hθσ]
    · change Φ (tameSection p h (TamePresentation.tau p)) = _
      rw [tameSection_inertia, hmark, hθτ]
  let proj : W[Heisenberg half, Δ, T] →ₜ* T :=
    ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hright : proj.comp Φ = q.comp (tameProjection p h) := by
    apply hom_ext p h
    intro g
    change (Φ (generator p h g)).right = q (tameProjection p h (generator p h g))
    rw [hmark]
    cases g
    · rw [hθσ, tameProjection_frobenius]
      rfl
    · rw [hθτ, tameProjection_inertia]
      rfl
    · rw [hθ₀', tameProjection_wildZero, map_one, SemidirectProduct.one_right]
    · rw [hθ₁, tameProjection_wildOne, map_one, SemidirectProduct.right_inl]
  refine ⟨Φ, hSection, (hmark .wildZero).trans hθ₀', (hmark .wildOne).trans hθ₁,
    fun x => DFunLike.congr_fun hright x, ?_⟩
  intro x z
  obtain ⟨y, rfl⟩ := hπ x
  change ((φ (π y)).left z).first = _
  rw [hφ]
  exact relativeLift_first_eq_unramifiedCarry p h q d i hi θ hθs 1 B hθ₀ hθ₁
    (fun _ => rfl) (fun _ => rfl) y z

open ClassFieldTower.Cohomology ClassFieldTower.ProP

variable [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The unramified carry character cups trivially with each marked regular character
on the actual model open subgroup. The second face is zero on tame elements and
cyclotomic wild conjugates and has the prescribed regular profile. -/
theorem exists_tame_regular_characters_cup_eq_zero (hp : 2 < p) (h : ℤ_[p]ˣ)
    {f : ℕ} [NeZero (f * p ^ 1)]
    (q : TamePresentation.Carrier p →ₜ* T) (κ : T →ₜ* Δ)
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (d : T →* Multiplicative (ZMod (f * p ^ 1))) (i : Δ → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f (p ^ 1) (d t).toAdd (i z))
    (b : Δ → R[p]) (hhalf : half + half = 1) :
    let X := ((κ.comp q).comp (tameProjection p h)).toMonoidHom.ker
    let e := ZMod.ringEquivCongr (pow_one p)
    ∃ a c : ContinuousH1ZMod (p := p) (G := X),
      (∀ x : X, a (Additive.ofMul x) =
        e (unramifiedCarry f (p ^ 1) (d (q (tameProjection p h x.val))).toAdd (i 1))) ∧
      (∀ t (x : X), x.val = tameSection p h t → c (Additive.ofMul x) = 0) ∧
      (∀ t (x : X), x.val = tameSection p h t * generator p h .wildZero * (tameSection p h t)⁻¹ →
        c (Additive.ofMul x) = 0) ∧
      (∀ t (x : X), x.val = tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        c (Additive.ofMul x) = e (b (κ (q t)))) ∧
      continuousH1CupClassLifted a c = 0 := by
  intro X e
  let ν := (κ.comp q).comp (tameProjection p h)
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp (ProCGroups.ContinuousMonoidHom.isClosed_ker ν).isCompact
  let : TopologicalSpace (Heisenberg (e half)) := ⊥
  let : DiscreteTopology (Heisenberg (e half)) := ⟨rfl⟩
  obtain ⟨Φ, hsection, hx₀, hx₁, hright, hfirst⟩ :=
    exists_modelLift_unramified_regular p (half := half) hp h q d i hi b
  let eval (w : W[Heisenberg half, Δ, T]) : Heisenberg (e half) :=
    ⟨e (w.left 1).first, e (w.left 1).second, e (w.left 1).central⟩
  let Θ : X →ₜ* Heisenberg (e half) :=
    { toFun := fun x => eval (Φ x.val)
      map_one' := by
        change eval (Φ 1) = 1
        rw [map_one]
        apply Heisenberg.ext <;> exact e.map_zero
      map_mul' := fun x y => by
        have hxRight : κ (Φ x.val).right = 1 := by
          rw [hright]
          exact MonoidHom.mem_ker.mp x.property
        have heval : (Φ (x.val * y.val)).left (1 : Δ) = (Φ x.val).left 1 * (Φ y.val).left 1 := by
          rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hxRight, mul_one]
        apply Heisenberg.ext
        · change e ((Φ (x.val * y.val)).left 1).first = _
          rw [heval, Heisenberg.first_mul, map_add]
          rfl
        · change e ((Φ (x.val * y.val)).left 1).second = _
          rw [heval, Heisenberg.second_mul, map_add]
          rfl
        · change e ((Φ (x.val * y.val)).left 1).central = _
          rw [heval, Heisenberg.central_mul, map_add, map_add, map_mul, map_sub, map_mul, map_mul]
          rfl
      continuous_toFun := (continuous_of_discreteTopology (f := eval)).comp
        (Φ.continuous_toFun.comp continuous_subtypeVal) }
  let a : ContinuousH1ZMod (p := p) (G := X) :=
    { toFun := fun x => (Θ x.toMul).first
      map_zero' := by
        change (Θ 1).first = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).first = _
        rw [map_mul, Heisenberg.first_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.first)).comp
        Θ.continuous_toFun }
  let c : ContinuousH1ZMod (p := p) (G := X) :=
    { toFun := fun x => (Θ x.toMul).second
      map_zero' := by
        change (Θ 1).second = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).second = _
        rw [map_mul, Heisenberg.second_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.second)).comp
        Θ.continuous_toFun }
  refine ⟨a, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change e ((Φ x.val).left 1).first = _
    rw [hfirst]
  · intro t x hx
    change e ((Φ x.val).left 1).second = 0
    rw [hx]
    have ht := DFunLike.congr_fun hsection t
    change Φ (tameSection p h t) = _ at ht
    rw [ht]
    exact e.map_zero
  · intro t x hx
    change e ((Φ x.val).left 1).second = 0
    rw [hx, map_mul, map_mul, map_inv, hx₀, mul_one, mul_inv_cancel]
    exact e.map_zero
  · intro t x hx
    change e ((Φ x.val).left 1).second = _
    rw [hx, map_mul, map_mul, map_inv, hx₁]
    let g := Φ (tameSection p h t)
    have hg : g.right = q t := (hright _).trans
      (congrArg q (DFunLike.congr_fun (tameProjection_comp_tameSection p h) t))
    let B : Δ → Heisenberg half := fun z => ⟨0, b z, 0⟩
    change e ((g * SemidirectProduct.inl B * g⁻¹).left 1).second = e (b (κ (q t)))
    rw [permutationalWreathProduct_mul_left_apply, permutationalWreathProduct_mul_left_apply,
      permutationalWreathProduct_inv_left_apply, SemidirectProduct.mul_right,
      SemidirectProduct.right_inl, mul_one, ← mul_smul, mul_inv_cancel, one_smul,
      hTranslate, one_mul, hg]
    apply congrArg e
    change (g.left 1).second + b (κ (q t)) + -(g.left 1).second = b (κ (q t))
    abel
  · have hhalf' : e half + e half = 1 := by rw [← map_add, hhalf, map_one]
    exact (exists_heisenbergLift_iff_cup_eq_zero hhalf' a c).mp ⟨Θ, fun _ => rfl, fun _ => rfl⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable {T Δ : Type*} [Group T] [MulAction T Δ] [Finite T] [Finite Δ]

local notation "R" => ZMod (p ^ depth)
local notation "W[" half "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable {half : ZMod (p ^ depth)}
variable [TopologicalSpace (PermutationalWreathProduct (Heisenberg half) Δ T)]
  [Finite (PermutationalWreathProduct (Heisenberg half) Δ T)]
  [DiscreteTopology (PermutationalWreathProduct (Heisenberg half) Δ T)]

include hf in
/-- With scalar wild profile zero, arbitrary regular profiles on the second
Heisenberg axis kill the original full relator. The tame lift may have a
nonzero first face. Both parity cases use the same original auxiliary word,
and no inverse-character congruence is added to the lift function. -/
theorem wildRelator_eq_one_of_secondAxis
    (hp : 2 < p) (s : TamePresentation.Carrier (p ^ f) →ₜ* W[half])
    (B : ℕ → Δ → R) (hB₀ : B 0 = 0) :
    wildRelator p f n depth g β a b
      (s (TamePresentation.sigma (p ^ f))) (s (TamePresentation.tau (p ^ f)))
      (fun i => SemidirectProduct.inl (fun z => (⟨0, B i z, 0⟩ : Heisenberg half))) = 1 := by
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let E := PermutationalWreathProduct (Multiplicative R) Δ T
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let first : Heisenberg half →* Multiplicative R :=
    { toFun := fun w => Multiplicative.ofAdd w.first
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F : W[half] →ₜ* E :=
    ⟨permutationalWreathProductMapLeft first, continuous_of_discreteTopology⟩
  let σ := s (TamePresentation.sigma (p ^ f))
  let τ := s (TamePresentation.tau (p ^ f))
  let inl : (Δ → Heisenberg half) →* W[half] := SemidirectProduct.inl
  let v (i : ℕ) (z : Δ) : Heisenberg half := ⟨0, B i z, 0⟩
  let x (i : ℕ) := inl (v i)
  let y := wildAuxiliary p f β a b σ τ (x 1)
  have hTame : F σ * F τ * (F σ)⁻¹ = (F τ) ^ (p ^ f) := by
    change (F.comp s) (TamePresentation.sigma (p ^ f)) *
      (F.comp s) (TamePresentation.tau (p ^ f)) *
      ((F.comp s) (TamePresentation.sigma (p ^ f)))⁻¹ =
      ((F.comp s) (TamePresentation.tau (p ^ f))) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hNorm : normalizedWord p
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p])) 1 τ 1 = 1 := by
    have hnorm := congrArg s (normalizedWord_one_tame p f hf
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p])) 1)
    rw [map_normalizedWord, map_one] at hnorm
    exact hnorm
  have hFx : F (x 1) = 1 := rfl
  have hFy : F y = 1 := by
    change F (wildAuxiliary p f β a b σ τ (x 1)) = 1
    rw [map_wildAuxiliary, hFx]
    exact wildAuxiliary_one_of_tame_relation p hp f β a b (F σ) (F τ) hTame
  have hYRight : y.right = 1 := congrArg SemidirectProduct.right hFy
  have hYFirst (z : Δ) : (y.left z).first = 0 :=
    congrArg (fun w : E => (w.left z).toAdd) hFy
  have hY : y = inl y.left := SemidirectProduct.ext rfl hYRight
  have hx₀ : x 0 = 1 := by
    have hv₀ : v 0 = 1 := by
      funext z
      change (⟨0, B 0 z, 0⟩ : Heisenberg half) = 1
      rw [congrFun hB₀ z]
      rfl
    change inl (v 0) = 1
    rw [hv₀, map_one]
  have hxPower : x 1 ^ (p ^ depth) = 1 := by
    have hpower : v 1 ^ (p ^ depth) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    change (inl (v 1)) ^ (p ^ depth) = 1
    rw [← map_pow, hpower, map_one]
  have hComm (v w : Δ → Heisenberg half)
      (hv : ∀ z, (v z).first = 0) (hw : ∀ z, (w z).first = 0) :
      commutatorWord (inl v) (inl w) = 1 := by
    have hc : Commute v w := by
      change v * w = w * v
      funext z
      exact (heisenberg_commute_of_first_eq_zero (v z) (w z) (hv z) (hw z)).eq
    change ⁅inl v, inl w⁆ = 1
    exact commutatorElement_eq_one_iff_commute.mpr (hc.map inl)
  have hPair (i j : ℕ) : commutatorWord (x i) (x j) = 1 :=
    hComm (v i) (v j) (fun _ => rfl) (fun _ => rfl)
  have hAux : commutatorWord (x 1) y = 1 := by
    rw [hY]
    exact hComm (v 1) y.left (fun _ => rfl) hYFirst
  have hProduct : commutatorProduct n x y = 1 := by
    by_cases hn : n % 2 = 0
    · simp only [commutatorProduct, ite_eq_left hn, hPair, List.map_const',
        List.prod_replicate, one_pow]
    · simp only [commutatorProduct, ite_eq_right hn, hAux, hPair, List.map_const',
        List.prod_replicate, one_pow, mul_one]
  change wildRelator p f n depth g β a b σ τ x = 1
  simp only [wildRelator, hx₀, mul_one, mul_inv_cancel, inv_one, hNorm, padicPower,
    one_profinitePower, one_mul, hxPower]
  exact hProduct


variable [TopologicalSpace T] [DiscreteTopology T]

/-- The carry section and every regular second-axis profile descend to the
full original presentation. The descended homomorphism preserves its original
tame section and projection and all `n + 1` wild generator values. -/
theorem exists_modelLift_unramified_regular
    (hp : 2 < p) {m : ℕ} [NeZero (m * p ^ depth)]
    (q : TamePresentation.Carrier (p ^ f) →ₜ* T)
    (d : T →* Multiplicative (ZMod (m * p ^ depth))) (i : Δ → Fin m)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift m (p ^ depth) (d t).toAdd (i z))
    (A : Fin n → Δ → R) :
    let profile (j : Fin (n + 1)) (z : Δ) : Heisenberg half :=
      ⟨0, Fin.cases 0 A j z, 0⟩
    ∃ Φ : Carrier p f n depth g β a b →ₜ* W[half],
      Φ.comp (tameSection p f n depth g β a b) =
        (unramifiedCarryWreathSection d i hi).comp q ∧
      (∀ j : Fin (n + 1), Φ (generator p f n depth g β a b (.inr j)) =
        SemidirectProduct.inl (profile j)) ∧
      ∀ x, (Φ x).right = q (tameProjection p f n depth g β a b hf x) := by
  intro profile
  let s := (unramifiedCarryWreathSection (half := half) d i hi).comp q
  obtain ⟨θ, hθSec, hθWild⟩ :=
    exists_relativeFreeLift_unramifiedCarry p f n depth q d i hi profile
  have hθσ : θ (relativeGenerator p f n (.inl .frobenius)) =
      s (TamePresentation.sigma (p ^ f)) := by
    rw [← relativeTameSection_sigma]
    exact DFunLike.congr_fun hθSec (TamePresentation.sigma (p ^ f))
  have hθτ : θ (relativeGenerator p f n (.inl .inertia)) =
      s (TamePresentation.tau (p ^ f)) := by
    rw [← relativeTameSection_tau]
    exact DFunLike.congr_fun hθSec (TamePresentation.tau (p ^ f))
  let B (j : ℕ) : Δ → R :=
    if hj : j < n + 1 then Fin.cases 0 A ⟨j, hj⟩ else 0
  have hB₀ : B 0 = 0 := by
    change (if hj : 0 < n + 1 then
      Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0 A ⟨0, hj⟩ else 0) = 0
    rw [dite_eq_left (Nat.zero_lt_succ n)]
    rfl
  have hSequence : (fun j => θ (wildSequence n (relativeGenerator p f n) j)) =
      fun j => SemidirectProduct.inl (fun z => (⟨0, B j z, 0⟩ : Heisenberg half)) := by
    funext j
    by_cases hj : j < n + 1
    · change θ (if hj' : j < n + 1 then relativeGenerator p f n (.inr ⟨j, hj'⟩)
        else 1) = _
      rw [dite_eq_left hj, hθWild]
      change SemidirectProduct.inl (profile ⟨j, hj⟩) = SemidirectProduct.inl
        (fun z => (⟨0, (if hj' : j < n + 1 then
          Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0 A ⟨j, hj'⟩ else 0) z, 0⟩ :
          Heisenberg half))
      rw [dite_eq_left hj]
    · change θ (if hj' : j < n + 1 then relativeGenerator p f n (.inr ⟨j, hj'⟩)
        else 1) = _
      rw [dite_eq_right hj, map_one]
      change 1 = SemidirectProduct.inl
        (fun z => (⟨0, (if hj' : j < n + 1 then
          Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0 A ⟨j, hj'⟩ else 0) z, 0⟩ :
          Heisenberg half))
      rw [dite_eq_right hj]
      exact (map_one (SemidirectProduct.inl : (Δ → Heisenberg half) →* W[half])).symm
  let r₀ := relativeWildRelator p f n depth g β a b
  have hRel : θ r₀ = 1 := by
    change θ (relativeWildRelator p f n depth g β a b) = 1
    rw [relativeWildRelator_eq, map_wildRelator, hθσ, hθτ, hSequence]
    exact wildRelator_eq_one_of_secondAxis p f n depth hf g β a b hp s B hB₀
  let N := closedNormalClosure ({r₀} : Set (RelativeFree p f n))
  have hN : N ≤ θ.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker θ)
    intro x hx
    apply MonoidHom.mem_ker.mpr
    rw [Set.mem_singleton_iff.mp hx]
    exact hRel
  obtain ⟨e, he⟩ := exists_relativePresentationEquiv p f n depth g β a b
  let ψ : RelativeFree p f n ⧸ N →ₜ* W[half] :=
    ProCGroups.QuotientGroup.liftₜ N θ hN
  let Φ : Carrier p f n depth g β a b →ₜ* W[half] :=
    ψ.comp (ContinuousMonoidHom.ofClass e.symm)
  let qF := fromRelativeFree p f n depth g β a b
  have hΦ (x : RelativeFree p f n) : Φ (qF x) = θ x := by
    change ψ (e.symm (qF x)) = θ x
    rw [← he x, e.symm_apply_apply]
    exact ProCGroups.QuotientGroup.liftₜ_apply_mk N θ hN x
  have hMark (j : Generator n) : Φ (generator p f n depth g β a b j) =
      θ (relativeGenerator p f n j) := hΦ (relativeGenerator p f n j)
  have hSection : Φ.comp (tameSection p f n depth g β a b) = s := by
    apply TamePresentation.hom_ext
    · change Φ (tameSection p f n depth g β a b (TamePresentation.sigma (p ^ f))) = _
      rw [tameSection_frobenius, hMark, hθσ]
    · change Φ (tameSection p f n depth g β a b (TamePresentation.tau (p ^ f))) = _
      rw [tameSection_inertia, hMark, hθτ]
  let proj : W[half] →ₜ* T :=
    ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hProjection : proj.comp Φ = q.comp (tameProjection p f n depth g β a b hf) := by
    apply hom_ext p f n depth g β a b
    intro j
    change (Φ (generator p f n depth g β a b j)).right =
      q (tameProjection p f n depth g β a b hf (generator p f n depth g β a b j))
    rw [hMark]
    cases j with
    | inl j =>
      cases j
      · rw [hθσ, tameProjection_frobenius]
        rfl
      · rw [hθτ, tameProjection_inertia]
        rfl
    | inr j => rw [hθWild, tameProjection_wild, SemidirectProduct.right_inl, map_one]
  exact ⟨Φ, hSection, fun j => (hMark (.inr j)).trans (hθWild j),
    fun x => DFunLike.congr_fun hProjection x⟩

open ClassFieldTower.Cohomology ClassFieldTower.ProP

variable [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The actual full model carry lift gives continuous characters on its same
finite tame preimage whose integral cup is zero. Their values retain the tame
carry, the zero scalar coordinate, and every original regular profile. -/
theorem exists_tame_regular_characters_cup_eq_zero
    (hp : 2 < p) {m : ℕ} [NeZero (m * p ^ depth)]
    (q : TamePresentation.Carrier (p ^ f) →ₜ* T) (κ : T →ₜ* Δ)
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (d : T →* Multiplicative (ZMod (m * p ^ depth))) (i : Δ → Fin m)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift m (p ^ depth) (d t).toAdd (i z))
    (A : Fin n → Δ → R) (hhalf : half + half = 1) :
    let X := ((κ.comp q).comp (tameProjection p f n depth g β a b hf)).toMonoidHom.ker
    ∃ α η : ContinuousH1ZMod (p := p ^ depth) (G := X),
      (∀ (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t →
          α (Additive.ofMul x) =
            unramifiedCarry m (p ^ depth) (d (q t)).toAdd (i 1) ∧
          η (Additive.ofMul x) = 0) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr 0) *
            (tameSection p f n depth g β a b t)⁻¹ →
          α (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = 0) ∧
      (∀ (k : Fin n) (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr k.succ) *
            (tameSection p f n depth g β a b t)⁻¹ →
          α (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = A k (κ (q t))) ∧
      continuousH1CupClassLifted (p := p ^ depth) (G := X) α η = 0 := by
  intro X
  let ν := (κ.comp q).comp (tameProjection p f n depth g β a b hf)
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp (ProCGroups.ContinuousMonoidHom.isClosed_ker ν).isCompact
  let : TopologicalSpace (Heisenberg half) := ⊥
  let : DiscreteTopology (Heisenberg half) := ⟨rfl⟩
  obtain ⟨Φ, hSection, hWild, hRight⟩ :=
    exists_modelLift_unramified_regular p f n depth hf g β a b
      (half := half) hp q d i hi A
  let Θ : X →ₜ* Heisenberg half :=
    { toFun := fun x => (Φ x.val).left 1
      map_one' := by
        change (Φ 1).left 1 = 1
        rw [map_one]
        rfl
      map_mul' := fun x y => by
        have hxRight : κ (Φ x.val).right = 1 := by
          rw [hRight]
          exact MonoidHom.mem_ker.mp x.property
        change (Φ (x.val * y.val)).left 1 =
          (Φ x.val).left 1 * (Φ y.val).left 1
        rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate,
          hxRight, mul_one]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun w : W[half] => w.left 1)).comp
          (Φ.continuous_toFun.comp continuous_subtypeVal) }
  let α : ContinuousH1ZMod (p := p ^ depth) (G := X) :=
    { toFun := fun x => (Θ x.toMul).first
      map_zero' := by
        change (Θ 1).first = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).first = _
        rw [map_mul, Heisenberg.first_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.first)).comp
        Θ.continuous_toFun }
  let η : ContinuousH1ZMod (p := p ^ depth) (G := X) :=
    { toFun := fun x => (Θ x.toMul).second
      map_zero' := by
        change (Θ 1).second = 0
        rw [map_one]
        rfl
      map_add' := fun x y => by
        change (Θ (x.toMul * y.toMul)).second = _
        rw [map_mul, Heisenberg.second_mul]
      continuous_toFun := (continuous_of_discreteTopology (f := Heisenberg.second)).comp
        Θ.continuous_toFun }
  have hScalar : Φ (generator p f n depth g β a b (.inr 0)) = 1 := by
    rw [hWild]
    rfl
  refine ⟨α, η, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    have hΦ : Φ x.val = (unramifiedCarryWreathSection (half := half) d i hi) (q t) := by
      rw [hx]
      exact DFunLike.congr_fun hSection t
    constructor
    · change ((Φ x.val).left 1).first = _
      rw [hΦ]
      rfl
    · change ((Φ x.val).left 1).second = 0
      rw [hΦ]
      rfl
  · intro t x hx
    have hΦ : Φ x.val = 1 := by
      rw [hx, map_mul, map_mul, map_inv, hScalar, mul_one, mul_inv_cancel]
    constructor
    · change ((Φ x.val).left 1).first = 0
      rw [hΦ]
      rfl
    · change ((Φ x.val).left 1).second = 0
      rw [hΦ]
      rfl
  · intro k t x hx
    let w := Φ (tameSection p f n depth g β a b t)
    let profile : Δ → Heisenberg half := fun z => ⟨0, A k z, 0⟩
    have hProfile : Φ (generator p f n depth g β a b (.inr k.succ)) =
        SemidirectProduct.inl profile := hWild k.succ
    have hw : w.right = q t := (hRight _).trans
      (congrArg q (DFunLike.congr_fun (tameProjection_comp_tameSection p f n depth g β a b hf) t))
    have hConj : (w * SemidirectProduct.inl profile * w⁻¹).left 1 =
        w.left 1 * profile (κ (q t)) * (w.left 1)⁻¹ := by
      rw [permutationalWreathProduct_mul_left_apply,
        permutationalWreathProduct_mul_left_apply,
        permutationalWreathProduct_inv_left_apply, SemidirectProduct.mul_right,
        SemidirectProduct.right_inl, mul_one, ← mul_smul, mul_inv_cancel, one_smul,
        hTranslate, one_mul, hw]
      rfl
    have hΦ : Φ x.val = w * SemidirectProduct.inl profile * w⁻¹ := by
      rw [hx, map_mul, map_mul, map_inv, hProfile]
    have hLeft : (Φ x.val).left 1 =
        w.left 1 * profile (κ (q t)) * (w.left 1)⁻¹ :=
      (congrArg (fun y : W[half] => y.left 1) hΦ).trans hConj
    constructor
    · change ((Φ x.val).left 1).first = 0
      rw [hLeft]
      change (w.left 1).first + 0 + -(w.left 1).first = 0
      rw [add_zero, add_neg_cancel]
    · change ((Φ x.val).left 1).second = A k (κ (q t))
      rw [hLeft]
      change (w.left 1).second + A k (κ (q t)) + -(w.left 1).second = A k (κ (q t))
      rw [add_comm (w.left 1).second, add_assoc, add_neg_cancel, add_zero]
  · obtain ⟨l, hl, _⟩ := exists_cupCocycleLift_of_heisenbergLift
      hhalf (ContinuousMonoidHom.id X) α η Θ (fun _ => rfl) (fun _ => rfl)
    exact (exists_integralCocycleSection_iff_class_eq_zero
      (continuousH1CupHomogeneousTwoCocycleLifted α η)).mp ⟨l, hl⟩

end JannsenWingberg.FiniteExtensionModel
