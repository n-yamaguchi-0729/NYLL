/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.TameCupTrace
public import Nyll.JannsenWingberg.Presentation.RelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Tame.Tame

/-!
# The relative free lift of the tame cup product

The finite cyclic carry gives a section of the Heisenberg wreath product over
the tame group. The relative free property extends this section with arbitrary
wild images in the finite coefficient group.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Presentations ProCGroups.WreathProducts

namespace JannsenWingberg

variable {T ι : Type*} [Group T] [MulAction T ι]
variable {Q f : ℕ} {half : ZMod Q}

local notation "W[" half ", " ι ", " T "]" => PermutationalWreathProduct (Heisenberg half) ι T

section CarrySection

variable [TopologicalSpace T] [DiscreteTopology T] [TopologicalSpace W[half, ι, T]]
variable [NeZero (f * Q)]

/-- Pull back the cyclic carry along the tame degree map and place it on the
first coordinate line of the Heisenberg functions. -/
def unramifiedCarryWreathSection (d : T →* Multiplicative (ZMod (f * Q))) (i : ι → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f Q (d t).toAdd (i z)) :
    T →ₜ* W[half, ι, T] where
  toFun t := ⟨fun z => ⟨unramifiedCarry f Q (d t).toAdd (i z), 0, 0⟩, t⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext z
      have h := congrArg (fun w => w.left.toAdd (i z)) ((cyclicCarrySection f Q).map_one)
      change unramifiedCarry f Q 0 (i z) = 0 at h
      change (⟨unramifiedCarry f Q (d 1).toAdd (i z), 0, 0⟩ : Heisenberg half) = ⟨0, 0, 0⟩
      rw [map_one d, toAdd_one, h]
    · rfl
  map_mul' t u := by
    apply SemidirectProduct.ext
    · funext z
      rw [permutationalWreathProduct_mul_left_apply]
      have h := congrArg (fun w => w.left.toAdd (i z))
        ((cyclicCarrySection f Q).map_mul (d t) (d u))
      change unramifiedCarry f Q ((d t) * (d u)).toAdd (i z) =
        unramifiedCarry f Q (d t).toAdd (i z) +
          unramifiedCarry f Q (d u).toAdd (unramifiedShift f Q (d t).toAdd (i z)) at h
      apply Heisenberg.ext
      · change unramifiedCarry f Q (d (t * u)).toAdd (i z) =
          unramifiedCarry f Q (d t).toAdd (i z) +
            unramifiedCarry f Q (d u).toAdd (i (t⁻¹ • z))
        rw [map_mul d, hi, h]
      · change 0 = 0 + 0
        rw [add_zero]
      · change 0 = 0 + 0 + half * (_ * 0 - 0 * _)
        rw [mul_zero, zero_mul, sub_self, mul_zero, add_zero, add_zero]
    · rfl
  continuous_toFun := continuous_of_discreteTopology

/-- At tame degree zero, the section is the pure tame inclusion. -/
theorem unramifiedCarryWreathSection_of_degree_zero
    (d : T →* Multiplicative (ZMod (f * Q))) (i : ι → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f Q (d t).toAdd (i z))
    (t : T) (ht : d t = 1) :
    (unramifiedCarryWreathSection d i hi t : W[half, ι, T]) = SemidirectProduct.inr t := by
  apply SemidirectProduct.ext
  · funext z
    have h := congrArg (fun w => w.left.toAdd (i z)) ((cyclicCarrySection f Q).map_one)
    change unramifiedCarry f Q 0 (i z) = 0 at h
    change (⟨unramifiedCarry f Q (d t).toAdd (i z), 0, 0⟩ : Heisenberg half) = ⟨0, 0, 0⟩
    rw [ht, toAdd_one, h]
  · rfl

/-- At tame degree one, the section has the Frobenius carry in its first coordinate. -/
theorem unramifiedCarryWreathSection_of_degree_one
    (d : T →* Multiplicative (ZMod (f * Q))) (i : ι → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f Q (d t).toAdd (i z))
    (t : T) (ht : d t = Multiplicative.ofAdd 1) :
    (unramifiedCarryWreathSection d i hi t : W[half, ι, T]) =
      ⟨fun z => ⟨unramifiedCarry f Q 1 (i z), 0, 0⟩, t⟩ := by
  change (⟨fun z => ⟨unramifiedCarry f Q (d t).toAdd (i z), 0, 0⟩, t⟩ : W[half, ι, T]) = _
  rw [ht]
  rfl

end CarrySection

namespace Model

variable (p : ℕ) [Fact p.Prime]
variable [Finite ι] [Finite T] [TopologicalSpace T] [DiscreteTopology T]

local notation "R[" p "]" => ZMod (p ^ 1)

variable {half : R[p]}
variable [TopologicalSpace W[half, ι, T]] [DiscreteTopology W[half, ι, T]]

/-- The tame carry section and chosen wild Heisenberg functions give a continuous
homomorphism from the relative free group. -/
theorem exists_relativeFreeLift_unramifiedCarry
    {f : ℕ} [NeZero (f * p ^ 1)]
    (q : TamePresentation.Carrier p →ₜ* T)
    (d : T →* Multiplicative (ZMod (f * p ^ 1))) (i : ι → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f (p ^ 1) (d t).toAdd (i z))
    (a₀ a₁ : ι → Heisenberg half) :
    ∃ θ : RelativeFree p →ₜ* W[half, ι, T],
      θ.comp (relativeTameSection p) = (unramifiedCarryWreathSection d i hi).comp q ∧
      θ (relativeGenerator p .wildZero) = SemidirectProduct.inl a₀ ∧
      θ (relativeGenerator p .wildOne) = SemidirectProduct.inl a₁ := by
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos 1).ne'⟩
  let : Finite (W[half, ι, T]) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let s : TamePresentation.Carrier p →ₜ* W[half, ι, T] :=
    (unramifiedCarryWreathSection d i hi).comp q
  let g : Generator → W[half, ι, T]
    | .frobenius => s (TamePresentation.sigma p)
    | .inertia => s (TamePresentation.tau p)
    | .wildZero => SemidirectProduct.inl a₀
    | .wildOne => SemidirectProduct.inl a₁
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    change TamePresentation.relator p (s.toMonoidHom (TamePresentation.sigma p))
      (s.toMonoidHom (TamePresentation.tau p)) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff p _ _).mpr (TamePresentation.relation p), map_one]
  let K := (SemidirectProduct.rightHom : W[half, ι, T] →* T).ker
  have hpK : IsPGroup p K := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    refine ⟨1, Subtype.ext ?_⟩
    change (x : W[half, ι, T]) ^ (p ^ 1) = 1
    have hx : (x : W[half, ι, T]) = SemidirectProduct.inl (x : W[half, ι, T]).left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp x.property)
    have hpow : (x : W[half, ι, T]).left ^ (p ^ 1) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    rw [congrArg (fun w : W[half, ι, T] => w ^ (p ^ 1)) hx, ← map_pow, hpow, map_one]
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure {g .wildZero, g .wildOne}) := by
    have hsub : closedNormalClosure ({SemidirectProduct.inl a₀, SemidirectProduct.inl a₁} :
        Set W[half, ι, T]) ≤ K := by
      apply closedNormalClosure_le_closed_normal (isClosed_discrete _)
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
      · obtain rfl := Set.mem_singleton_iff.mp hw
        exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
    have hgroup : IsPGroup p (closedNormalClosure {g .wildZero, g .wildOne}) :=
      hpK.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    exact HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed ⟨inferInstance, hgroup⟩
  refine ⟨relativeLift p g ht hw, TamePresentation.hom_ext ?_ ?_, ?_, ?_⟩
  · change relativeLift p g ht hw (relativeTameSection p (TamePresentation.sigma p)) = s _
    rw [relativeTameSection_sigma]
    exact relativeLift_generator p g ht hw .frobenius
  · change relativeLift p g ht hw (relativeTameSection p (TamePresentation.tau p)) = s _
    rw [relativeTameSection_tau]
    exact relativeLift_generator p g ht hw .inertia
  · exact relativeLift_generator p g ht hw .wildZero
  · exact relativeLift_generator p g ht hw .wildOne

omit [Finite ι]

variable [Group ι] [Fintype ι]

/-- The relative free group has a determinant lift of the neutral unramified and cyclotomic
pair whose value on the additional wild relator has the prescribed weighted trace. -/
theorem exists_relativeFreeLift_unramifiedCyclotomic_trace
    {f : ℕ} [NeZero (f * p ^ 1)]
    {I : Type*} [Fintype I] (hf : 0 < f) (v : ι ≃ I × Fin f)
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* ι) (hTranslate : ∀ (t : T) (z : ι), t⁻¹ • z = z * κ t)
    (d : T →* Multiplicative (ZMod (f * p ^ 1)))
    (hi : ∀ t z, (v (t⁻¹ • z)).2 = unramifiedShift f (p ^ 1) (d t).toAdd (v z).2)
    (hds : d (q (TamePresentation.sigma p)) = Multiplicative.ofAdd 1)
    (hdt : d (q (TamePresentation.tau p)) = 1)
    (χ : ι →* ℤ_[p]ˣ) (b : R[p])
    (hm : χ (κ (q (TamePresentation.tau p))) ^ (p - 1) = 1)
    (hhalf : half + half = 1) (hσ : χ (κ (q (TamePresentation.sigma p))) = 1) :
    let χR := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    let h := χ (κ (q (TamePresentation.tau p)))
    ∃ θ : RelativeFree p →ₜ* W[half, ι, T],
      θ.comp (relativeTameSection p) =
        (unramifiedCarryWreathSection d (fun z => (v z).2) hi).comp q ∧
      (∀ x, (θ x).right = q (tameProjection p h (fromRelativeFree p h x))) ∧
      θ (relativeGenerator p .wildZero) =
        SemidirectProduct.inl (fun z => ⟨0, (χR z : R[p]) * b, 0⟩) ∧
      θ (relativeGenerator p .wildOne) = 1 ∧
      θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
        SemidirectProduct.inl (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd
          (-(unramifiedCarry f (p ^ 1) 1 (v z).2 * ((χR z : R[p]) * b))))) ∧
      modelCharacterTrace χR
        (fun z => ((θ (ProPResidual.mk p wild {freeTameRelator p}
          (freeWildRelator p h))).left z).central) = -(Fintype.card I : R[p]) * b := by
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos 1).ne'⟩
  let : Finite (W[half, ι, T]) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  let h := χ (κ τ)
  let χR := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
  let a : ι → Heisenberg half := fun z => ⟨0, (χR z : R[p]) * b, 0⟩
  obtain ⟨θ, htame, hzero, hone⟩ :=
    exists_relativeFreeLift_unramifiedCarry p q d (fun z => (v z).2) hi a 1
  have hs' : θ (relativeGenerator p .frobenius) =
      ⟨fun z => ⟨unramifiedCarry f (p ^ 1) 1 (v z).2, 0, 0⟩, σ⟩ := by
    rw [← relativeTameSection_sigma]
    change (θ.comp (relativeTameSection p)) (TamePresentation.sigma p) = _
    rw [htame]
    exact unramifiedCarryWreathSection_of_degree_one d _ hi σ hds
  have ht' : θ (relativeGenerator p .inertia) = SemidirectProduct.inr τ := by
    rw [← relativeTameSection_tau]
    change (θ.comp (relativeTameSection p)) (TamePresentation.tau p) = _
    rw [htame]
    exact unramifiedCarryWreathSection_of_degree_zero d _ hi τ hdt
  have he : ¬ p ∣ orderOf τ :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (orderOf_map_coprime_of_tame_relation q.toMonoidHom (TamePresentation.relation p)).symm
  have hrel : θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
      wildRelator p h (θ (relativeGenerator p .frobenius)) (θ (relativeGenerator p .inertia))
        (θ (relativeGenerator p .wildZero)) (θ (relativeGenerator p .wildOne)) := by
    rw [freeWildRelator, map_wildRelator, map_wildRelator]
    rfl
  have h₁ : θ (relativeGenerator p .wildOne) = 1 :=
    hone.trans (map_one (SemidirectProduct.inl : (ι → Heisenberg half) →* W[half, ι, T]))
  let proj : W[half, ι, T] →ₜ* T :=
    ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hproj : proj.comp θ = q.comp ((tameProjection p h).comp (fromRelativeFree p h)) := by
    apply relativeHom_ext p
    intro j
    change (θ (relativeGenerator p j)).right = q (tameProjection p h (generator p h j))
    cases j
    · rw [hs', tameProjection_frobenius]
    · rw [ht', tameProjection_inertia, SemidirectProduct.right_inr]
    · rw [hzero, tameProjection_wildZero, SemidirectProduct.right_inl, map_one]
    · rw [h₁, tameProjection_wildOne, SemidirectProduct.one_right, map_one]
  let u (z : ι) : R[p] := (χR z : R[p]) * b
  have hσ' (z : ι) : u (z * κ σ) = u z := by
    change (PadicInt.toZModPow 1) (↑(χ (z * κ σ)) : ℤ_[p]) * b =
      (PadicInt.toZModPow 1) (↑(χ z) : ℤ_[p]) * b
    rw [map_mul, hσ, mul_one]
  have hτ' (z : ι) : u (z * κ τ) = (PadicInt.toZModPow 1) (↑h : ℤ_[p]) * u z := by
    change (PadicInt.toZModPow 1) (↑(χ (z * κ τ)) : ℤ_[p]) * b =
      (PadicInt.toZModPow 1) (↑h : ℤ_[p]) * ((PadicInt.toZModPow 1) (↑(χ z) : ℤ_[p]) * b)
    rw [map_mul χ, Units.val_mul, map_mul, mul_assoc, mul_left_comm]
  have hOrder : h ^ orderOf τ = 1 := by
    change χ (κ τ) ^ orderOf τ = 1
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hcenter :
      θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
        SemidirectProduct.inl (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd
          (-(unramifiedCarry f (p ^ 1) 1 (v z).2 * u z)))) := by
    rw [hrel, hs', ht', hzero, h₁]
    exact wildRelator_cyclotomic_axis p κ hTranslate σ τ h u
      (fun z => unramifiedCarry f (p ^ 1) 1 (v z).2)
      (orderOf τ) (orderOf_pos _) he (pow_orderOf_eq_one _) hm hOrder hhalf hσ' hτ'
  refine ⟨θ, htame, fun x => DFunLike.congr_fun hproj x, hzero, h₁, hcenter, ?_⟩
  change modelCharacterTrace χR
    (fun z => ((θ (ProPResidual.mk p wild {freeTameRelator p}
      (freeWildRelator p h))).left z).central) = _
  rw [hcenter]
  exact modelCharacterTrace_neg_unramifiedCarry p hf v χR b

end Model

namespace FiniteExtensionModel

variable (p residueDegree n depth : ℕ) [Fact p.Prime]
variable [Finite ι] [Finite T] [TopologicalSpace T] [DiscreteTopology T]
variable {half₀ : ZMod (p ^ depth)}
variable [TopologicalSpace W[half₀, ι, T]] [DiscreteTopology W[half₀, ι, T]]

/-- The actual finite cyclic carry section and all `n + 1` prescribed wild
Heisenberg profiles extend over the relative free group at exponent `p^depth`.
The two original tame elements retain the residue-degree relation. -/
theorem exists_relativeFreeLift_unramifiedCarry
    {e : ℕ} [NeZero (e * p ^ depth)]
    (q : TamePresentation.Carrier (p ^ residueDegree) →ₜ* T)
    (d : T →* Multiplicative (ZMod (e * p ^ depth))) (i : ι → Fin e)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift e (p ^ depth) (d t).toAdd (i z))
    (a : Fin (n + 1) → ι → Heisenberg half₀) :
    ∃ θ : RelativeFree p residueDegree n →ₜ* W[half₀, ι, T],
      θ.comp (relativeTameSection p residueDegree n) =
        (unramifiedCarryWreathSection d i hi).comp q ∧
      ∀ j, θ (relativeGenerator p residueDegree n (Sum.inr j)) =
        SemidirectProduct.inl (a j) := by
  let : NeZero (p ^ depth) := ⟨(pow_pos (Fact.out : p.Prime).pos depth).ne'⟩
  let : Finite W[half₀, ι, T] := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let sectionMap : TamePresentation.Carrier (p ^ residueDegree) →ₜ* W[half₀, ι, T] :=
    (unramifiedCarryWreathSection d i hi).comp q
  let v : Generator n → W[half₀, ι, T]
    | Sum.inl .frobenius => sectionMap (TamePresentation.sigma (p ^ residueDegree))
    | Sum.inl .inertia => sectionMap (TamePresentation.tau (p ^ residueDegree))
    | Sum.inr j => SemidirectProduct.inl (a j)
  have ht : TamePresentation.relator (p ^ residueDegree) (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) = 1 := by
    change TamePresentation.relator (p ^ residueDegree)
      (sectionMap.toMonoidHom (TamePresentation.sigma (p ^ residueDegree)))
      (sectionMap.toMonoidHom (TamePresentation.tau (p ^ residueDegree))) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff (p ^ residueDegree) _ _).mpr
        (TamePresentation.relation (p ^ residueDegree)), map_one]
  let K := (SemidirectProduct.rightHom : W[half₀, ι, T] →* T).ker
  have hpK : IsPGroup p K := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    refine ⟨depth, Subtype.ext ?_⟩
    change (x : W[half₀, ι, T]) ^ (p ^ depth) = 1
    have hx : (x : W[half₀, ι, T]) = SemidirectProduct.inl (x : W[half₀, ι, T]).left :=
      SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp x.property)
    have hpow : (x : W[half₀, ι, T]).left ^ (p ^ depth) = 1 := by
      funext z
      rw [Pi.pow_apply, Pi.one_apply]
      exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
    rw [congrArg (fun w : W[half₀, ι, T] => w ^ (p ^ depth)) hx,
      ← map_pow, hpow, map_one]
  have hsub : closedNormalClosure (Set.range (fun j : Fin (n + 1) => v (Sum.inr j))) ≤ K := by
    apply closedNormalClosure_le_closed_normal (isClosed_discrete _)
    rintro w ⟨j, rfl⟩
    exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
  have hw : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun j : Fin (n + 1) => v (Sum.inr j)))) := by
    have hgroup : IsPGroup p
        (closedNormalClosure (Set.range (fun j : Fin (n + 1) => v (Sum.inr j)))) :=
      hpK.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    exact HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed ⟨inferInstance, hgroup⟩
  refine ⟨relativeLift p residueDegree n v ht hw, TamePresentation.hom_ext ?_ ?_, ?_⟩
  · change relativeLift p residueDegree n v ht hw
      (relativeTameSection p residueDegree n (TamePresentation.sigma (p ^ residueDegree))) =
        sectionMap _
    rw [relativeTameSection_sigma]
    exact relativeLift_generator p residueDegree n v ht hw (Sum.inl .frobenius)
  · change relativeLift p residueDegree n v ht hw
      (relativeTameSection p residueDegree n (TamePresentation.tau (p ^ residueDegree))) =
        sectionMap _
    rw [relativeTameSection_tau]
    exact relativeLift_generator p residueDegree n v ht hw (Sum.inl .inertia)
  · intro j
    exact relativeLift_generator p residueDegree n v ht hw (Sum.inr j)

end FiniteExtensionModel

end JannsenWingberg
