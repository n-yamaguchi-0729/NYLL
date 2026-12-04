/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.ProCGroups.ProP.ContinuousH1
import Nyll.JannsenWingberg.Arithmetic.KummerPowerClassCharacter
import Nyll.JannsenWingberg.Arithmetic.KummerCharacterConjugation
import Nyll.JannsenWingberg.Arithmetic.FixedFieldGaloisQuotient
import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
import Nyll.JannsenWingberg.Arithmetic.MarkedPerfectCup
import Nyll.GaloisCohomology.Kummer.Concrete.SemilinearConjugation
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerConjugation
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Module.ZMod

/-! # Power classes with the actual marked action on the open preimage -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open KummerTheory
open ProCGroups.ProC

universe u v

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

variable (K : Type u) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "H[" U "]" => ContinuousH1ZMod (p := p) (G := U)

local instance : IsTopologicalGroup Γ :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K Ω))

/-- Evaluation of inverse conjugation through the given closure comparison,
retaining the supplied field maps and their pointwise compatibility. -/
private theorem conjugationLift_commutes_of_comparison
    {K₀ E₀ Ω₀ Ω₁ : Type*} [Field K₀] [Field E₀] [Field Ω₀] [Field Ω₁]
    [Algebra K₀ Ω₀] [Algebra E₀ Ω₀] [Algebra E₀ Ω₁]
    (U : Subgroup Gal(Ω₀/K₀)) [U.Normal] (g : Gal(Ω₀/K₀))
    (f : Gal(Ω₁/E₀) → U) (j : Ω₀ ≃ₐ[E₀] Ω₁)
    (hj : ∀ (σ : Gal(Ω₁/E₀)) (x : Ω₀), j ((f σ : Gal(Ω₀/K₀)) x) = σ (j x))
    (τ : E₀ ≃+* E₀) :
    let l := j.symm.toRingEquiv.trans (g.toRingEquiv.trans j.toRingEquiv)
    ∀ (hl : ∀ y : E₀, l (algebraMap E₀ Ω₁ y) = algebraMap E₀ Ω₁ (τ y))
      (σ : Gal(Ω₁/E₀)),
      f ((semilinearGaloisConjugateEquiv τ l hl).symm σ) =
        MulAut.conjNormal g⁻¹ (f σ) := by
  intro l hl
  let d := semilinearGaloisConjugateEquiv τ l hl
  let c : MulAut U := MulAut.conjNormal g
  have hc (σ : Gal(Ω₁/E₀)) : f (d σ) = c (f σ) := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    apply j.injective
    rw [hj]
    change d σ (j y) = j (g ((f σ : Gal(Ω₀/K₀)) (g⁻¹ y)))
    rw [semilinearGaloisConjugateEquiv_apply, semilinearGaloisConjugate_apply]
    change j (g (j.symm (σ (j (g⁻¹ (j.symm (j y))))))) = _
    rw [j.symm_apply_apply, ← hj, j.symm_apply_apply]
  intro σ
  have h := congrArg c.symm (hc (d.symm σ))
  rw [d.apply_symm_apply, c.symm_apply_apply] at h
  have hInv : c.symm = (MulAut.conjNormal g⁻¹ : MulAut U) := by
    change (MulAut.conjNormal g : MulAut U)⁻¹ = _
    rw [map_inv]
  rw [hInv] at h
  exact h.symm

omit [CharZero K] in
private theorem exists_fixedFieldConjugationLift (U : OpenNormalSubgroup Γ)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E]
    (hFix : E.fixingSubgroup = U.toSubgroup) (g : Γ) :
    let f := fixedFieldAbsoluteEquiv K U.toOpenSubgroup E hFix
    let τ := (AlgEquiv.restrictNormalHom E g).toRingEquiv
    ∃ (l : SeparableClosure E ≃+* SeparableClosure E)
      (hl : ∀ y : E, l (algebraMap E (SeparableClosure E) y) =
        algebraMap E (SeparableClosure E) (τ y)),
      ∀ σ, f (separableKummerConjugationPullback E τ l hl σ) =
        MulAut.conjNormal g⁻¹ (f σ) := by
  intro f τ
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  have hRaw := exists_fixedFieldAbsoluteEquiv_commutes K U.toOpenSubgroup E hFix
  obtain ⟨j, hj⟩ := hRaw
  let l := j.symm.toRingEquiv.trans (g.toRingEquiv.trans j.toRingEquiv)
  have hl (y : E) : l (algebraMap E (SeparableClosure E) y) =
      algebraMap E (SeparableClosure E) (τ y) := by
    change j (g (j.symm (algebraMap E (SeparableClosure E) y))) = _
    rw [j.symm.commutes, ← g.restrictNormal_commutes, j.commutes]
    rfl
  refine ⟨l, hl, ?_⟩
  exact conjugationLift_commutes_of_comparison U.toSubgroup g (fun σ => f σ) j hj τ hl

omit [CharZero K] in
/-- The actual fixed-field comparison transports the conjugation formula for
these same two normalized Kummer characters, evaluated at an arbitrary element
of the original open subgroup. The closure lift is constructed internally. -/
private theorem fixedFieldKummerCharacters_conjugation
    (U : OpenNormalSubgroup Γ) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [Normal K E]
    (hFix : E.fixingSubgroup = U.toSubgroup) (hpE : (p : E) ≠ 0)
    {ζE : E} (hζE : IsPrimitiveRoot ζE p) (g : Γ) (u : ZMod p)
    (hAct : g (ζE : Ω) = (ζE : Ω) ^ u.val) (a : Eˣ)
    (c d : ContinuousH1ZMod (p := p) (G := Gal(SeparableClosure E/E)))
    (hc : primitiveKummerClassOfCharacter E p hζE c =
      separableKummerH1Class E ⟨p, (Fact.out : p.Prime).pos⟩ hpE a)
    (hd : primitiveKummerClassOfCharacter E p hζE d =
      separableKummerH1Class E ⟨p, (Fact.out : p.Prime).pos⟩ hpE
        (Units.map (AlgEquiv.restrictNormalHom E g).toRingEquiv.toMonoidHom a)) :
    let f := fixedFieldAbsoluteEquiv K U.toOpenSubgroup E hFix
    ∀ x : U.toOpenSubgroup,
      d (Additive.ofMul (f.symm x)) =
        u * c (Additive.ofMul (f.symm (MulAut.conjNormal g⁻¹ x))) := by
  intro f x
  have hConjugationRaw := exists_fixedFieldConjugationLift K U E hFix g
  obtain ⟨l, hl, hConjugation⟩ := hConjugationRaw
  let τ := (AlgEquiv.restrictNormalHom E g).toRingEquiv
  have hτ : τ ζE = ζE ^ u.val := by
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_apply E g ζE).trans hAct
  have hCharacter := primitiveKummerCharacter_conjugation E p hpE hζE τ l hl
    u hτ a c d hc hd (f.symm x)
  have hPullback : separableKummerConjugationPullback E τ l hl (f.symm x) =
      f.symm (MulAut.conjNormal g⁻¹ x) := by
    apply f.injective
    exact (hConjugation (f.symm x)).trans
      ((congrArg (MulAut.conjNormal g⁻¹) (f.apply_symm_apply x)).trans
        (f.apply_symm_apply (MulAut.conjNormal g⁻¹ x)).symm)
  exact hCharacter.trans
    (congrArg (fun y : Gal(SeparableClosure E/E) => u * c (Additive.ofMul y)) hPullback)

/-- Transfer the specified pointwise inverse-conjugation identity through the
same character equivalence. Evaluation is linear for the existing `ZMod` module,
so this calculation does not replace that module by a pointwise construction. -/
private theorem h1RestrictionEquiv_sectionAction_of_pointwise (q : ℕ)
    {G₀ G₁ : Type u} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [Group G₁] [TopologicalSpace G₁]
    {T₀ : Type v} [Group T₀] [TopologicalSpace T₀]
    (π : G₀ →ₜ* T₀) (s : T₀ →ₜ* G₀) (hs : π.comp s = ContinuousMonoidHom.id T₀)
    (J : Subgroup T₀) [J.Normal] (f : G₁ ≃ₜ* J.comap π.toMonoidHom)
    (t : T₀) (a : ZMod q)
    (c d : ContinuousH1ZMod (p := q) (G := G₁))
    (h : ∀ x : J.comap π.toMonoidHom,
      d (Additive.ofMul (f.symm x)) =
        a * c (Additive.ofMul (f.symm (MulAut.conjNormal (s t)⁻¹ x)))) :
    h1RestrictionEquiv (p := q) f d = a •
      sectionConjugationH1 q π s hs J (QuotientGroup.mk' J t)
        (h1RestrictionEquiv (p := q) f c) := by
  apply ContinuousAddMonoidHom.ext
  intro x
  have hInv : (s t)⁻¹ = s t⁻¹ := (map_inv s t).symm
  have hArg := congrArg (fun g : G₀ => f.symm (MulAut.conjNormal g x.toMul)) hInv
  have hValue := (h x.toMul).trans
    (congrArg (fun g : G₁ => a * c (Additive.ofMul g)) hArg)
  let ev : ContinuousH1ZMod (p := q) (G := J.comap π.toMonoidHom) →+ ZMod q :=
    { toFun := fun c => c x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hSmul := ZMod.map_smul ev a
    (sectionConjugationH1 q π s hs J (QuotientGroup.mk' J t) (h1RestrictionEquiv (p := q) f c))
  have hSection := sectionConjugationH1_apply q π s hs J t
    (h1RestrictionEquiv (p := q) f c) x.toMul
  exact hValue.trans (hSmul.trans (congrArg (fun z : ZMod q => a * z) hSection)).symm

/-- The actual normalized Kummer equivalence respects the original finite tame
quotient action. Both the fixed field and the Kummer and quotient equivalences
are the supplied values; this calculation constructs no replacements for them. -/
private theorem fixedFieldKummerPowerClass_action
    {T : Type v} [Group T] [TopologicalSpace T]
    (π : Γ →ₜ* T) (s : T →ₜ* Γ) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* (ZMod p)ˣ) (hJ : J.toSubgroup ≤ χ.ker)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E]
    (hFix : E.fixingSubgroup = (markedPreimage π J).toSubgroup)
    {ζE : E} (hζE : IsPrimitiveRoot ζE p)
    (hAct : ∀ g : Γ, g (ζE : Ω) = (ζE : Ω) ^ (↑(χ (π g)) : ZMod p).val)
    (gE : (T ⧸ J.toSubgroup) ≃* Gal(E/K))
    (hgE : ∀ t : T, gE (QuotientGroup.mk' J.toSubgroup t) =
      AlgEquiv.restrictNormalHom E (s t)) :
    let U := (markedPreimage π J).toOpenSubgroup
    let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    let : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
    let f := fixedFieldAbsoluteEquiv K U E hFix
    ∀ (eE : Additive (PowerClassGroup E n) ≃ₗ[ZMod p] H[Gal(SeparableClosure E/E)]),
      (∀ a : Eˣ, primitiveKummerClassOfCharacter E p hζE
        (eE (Additive.ofMul (powerClass E n a))) =
          separableKummerH1Class E n
            (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) a) →
      let e := eE.trans (h1RestrictionEquiv (p := p) f)
      ∀ δ x, e (powerClassRepresentation K E n (gE δ) x) =
        (↑(QuotientGroup.lift J.toSubgroup χ hJ δ) : ZMod p) •
          sectionConjugationH1 p π s hs J.toSubgroup δ (e x) := by
  intro U n instPower f eE heE e δ x
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  let : IsTopologicalGroup Gal(SeparableClosure E/E) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp E (SeparableClosure E)))
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hDeltaRaw := QuotientGroup.mk'_surjective J.toSubgroup δ
  obtain ⟨t, rfl⟩ := hDeltaRaw
  have hUnitRaw := QuotientGroup.mk'_surjective
    ((powMonoidHom p : Eˣ →* Eˣ).range) x.toMul
  obtain ⟨a, ha⟩ := hUnitRaw
  have hx' : x = Additive.ofMul (powerClass E n a) := congrArg Additive.ofMul ha.symm
  rw [hx']
  let τ := (AlgEquiv.restrictNormalHom E (s t)).toRingEquiv
  have hPowerRaw := powerClassRepresentation_apply K E n
    (gE (QuotientGroup.mk' J.toSubgroup t)) a
  have hUnit := congrArg (fun g : Gal(E/K) => Units.map g.toRingEquiv.toMonoidHom a) (hgE t)
  have hPower : powerClassRepresentation K E n (gE (QuotientGroup.mk' J.toSubgroup t))
      (Additive.ofMul (powerClass E n a)) =
      Additive.ofMul (powerClass E n (Units.map τ.toMonoidHom a)) :=
    hPowerRaw.trans (congrArg (fun u : Eˣ => Additive.ofMul (powerClass E n u)) hUnit)
  refine (congrArg e hPower).trans ?_
  have hs' : π (s t) = t := DFunLike.congr_fun hs t
  have hRootAction : (s t) (ζE : Ω) = (ζE : Ω) ^ (↑(χ t) : ZMod p).val :=
    (hAct (s t)).trans
      (congrArg (fun u : T => (ζE : Ω) ^ (↑(χ u) : ZMod p).val) hs')
  have hPointwise := fixedFieldKummerCharacters_conjugation K p
    (markedPreimage π J) E hFix hpE hζE (s t) (χ t : ZMod p) hRootAction a
    (eE (Additive.ofMul (powerClass E n a)))
    (eE (Additive.ofMul (powerClass E n (Units.map τ.toMonoidHom a))))
    (heE a) (heE (Units.map τ.toMonoidHom a))
  have hAction := h1RestrictionEquiv_sectionAction_of_pointwise p
    (G₀ := Γ) (G₁ := Gal(SeparableClosure E/E)) π s hs J.toSubgroup f t (χ t : ZMod p)
    (eE (Additive.ofMul (powerClass E n a)))
    (eE (Additive.ofMul (powerClass E n (Units.map τ.toMonoidHom a)))) hPointwise
  exact hAction

/-- In the chosen primitive-root coordinate, power classes correspond to the
characters of the original open preimage. The quotient acts through its actual
fixed-field automorphisms with the cyclotomic twist on the character side. -/
theorem exists_markedKummerPowerClassEquiv {T : Type v} [Group T] [TopologicalSpace T]
    (π : Γ →ₜ* T) (s : T →ₜ* Γ) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* (ZMod p)ˣ) (hJ : J.toSubgroup ≤ χ.ker)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (hAct : ∀ g : Γ, g ζ = ζ ^ ((χ (π g) : (ZMod p)ˣ) : ZMod p).val) :
    let U := (markedPreimage π J).toOpenSubgroup
    let E := IntermediateField.fixedField U.toSubgroup
    let A := sectionConjugationH1 p π s hs J.toSubgroup
    let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    letI : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
    ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      letI : FiniteDimensional K E := hFinite
      let f := fixedFieldAbsoluteEquiv K U E hFix
      ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE p) (gE : (T ⧸ J.toSubgroup) ≃* Gal(E/K))
        (e : Additive (PowerClassGroup E n) ≃ₗ[ZMod p] H[U]),
        (ζE : Ω) = ζ ∧
        (∀ a : Eˣ, primitiveKummerClassOfCharacter E p hζE
          (continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom f)
            (e (Additive.ofMul (powerClass E n a)))) =
          separableKummerH1Class E n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) a) ∧
        ∀ δ x, e (powerClassRepresentation K E n (gE δ) x) =
          (↑(QuotientGroup.lift J.toSubgroup χ hJ δ) : ZMod p) • (A δ) (e x) := by
  intro U E A n hFinite hFix f
  have hp : p.Prime := Fact.out
  let : FiniteDimensional K E := hFinite
  let : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
  have hFixed (g : U) : (g : Γ) ζ = ζ := by
    have hg : χ (π (g : Γ)) = 1 := MonoidHom.mem_ker.mp (hJ g.property)
    rw [hAct, hg, Units.val_one, ZMod.val_one'' hp.ne_one, pow_one]
  have hMem : ζ ∈ E :=
    (IntermediateField.mem_fixedField_iff U.toSubgroup ζ).mpr
      (fun σ hσ => hFixed ⟨σ, hσ⟩)
  let ζE : E := ⟨ζ, hMem⟩
  have hζE : IsPrimitiveRoot ζE p :=
    IsPrimitiveRoot.of_map_of_injective (f := E.subtype) hζ Subtype.val_injective
  have hζVal : (ζE : Ω) = ζ := rfl
  let : IsGalois K E := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  let : IsTopologicalGroup Gal(SeparableClosure E/E) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp E (SeparableClosure E)))
  have hsMon : π.toMonoidHom.comp s.toMonoidHom = MonoidHom.id T :=
    congrArg ContinuousMonoidHom.toMonoidHom hs
  have hFixPreimage : E.fixingSubgroup = J.toSubgroup.comap π.toMonoidHom := hFix
  have hQuotientRaw := exists_fixedFieldGaloisQuotient (K := K) («Ω» := Ω) (T := T)
    π.toMonoidHom s.toMonoidHom hsMon J.toSubgroup E hFixPreimage
  obtain ⟨gE, hgE⟩ := hQuotientRaw
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hKummerRaw := exists_primitiveKummerPowerClassCharacterEquiv E p hpE (ζ := ζE) hζE
  obtain ⟨eE, heE⟩ := hKummerRaw
  let kE : Additive (PowerClassGroup E n) ≃ₗ[ZMod p] H[Gal(SeparableClosure E/E)] := eE
  let e := kE.trans (h1RestrictionEquiv f)
  refine ⟨ζE, hζE, gE, e, hζVal, ?_, ?_⟩
  · intro a
    have he : continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom f)
        (e (Additive.ofMul (powerClass E n a))) = eE (Additive.ofMul (powerClass E n a)) := by
      apply ContinuousAddMonoidHom.ext
      intro x
      change eE (Additive.ofMul (powerClass E n a)) (Additive.ofMul (f.symm (f x.toMul))) = _
      exact congrArg (fun g : Gal(SeparableClosure E/E) =>
        eE (Additive.ofMul (powerClass E n a)) (Additive.ofMul g))
          (f.symm_apply_apply x.toMul)
    exact (congrArg (primitiveKummerClassOfCharacter E p hζE) he).trans (heE a)
  · have hRootAction (g : Γ) :
        g (ζE : Ω) = (ζE : Ω) ^ (↑(χ (π g)) : ZMod p).val :=
      (congrArg (fun z : Ω => g z) hζVal).trans
        ((hAct g).trans
          (congrArg (fun z : Ω => z ^ (↑(χ (π g)) : ZMod p).val) hζVal.symm))
    have hAction := fixedFieldKummerPowerClass_action K p π s hs J χ hJ E hFix
      hζE hRootAction gE hgE eE heE
    exact hAction

end JannsenWingberg.Arithmetic
