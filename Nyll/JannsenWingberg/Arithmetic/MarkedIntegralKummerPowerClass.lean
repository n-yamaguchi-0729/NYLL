/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerPowerClassCharacter
public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerCharacterConjugation
public import Nyll.JannsenWingberg.Arithmetic.FixedFieldConjugationLift
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Arithmetic.FixedFieldGaloisQuotient
public import Nyll.JannsenWingberg.Arithmetic.MarkedPerfectCup
public import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Module.ZMod

/-! # The original marked Kummer action at every positive exponent -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open CategoryTheory ContinuousCohomology KummerTheory ProCGroups.ProC

universe u v

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

/-- The cyclic character class in the coordinate of the specified original
primitive root, at any positive coefficient exponent. -/
noncomputable abbrev integralPrimitiveKummerClass (L : Type*) [Field L]
    (n : ℕ+) {ζ : L} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (c : ContinuousH1ZMod (p := (n : ℕ)) (G := Gal(SeparableClosure L/L))) :
    continuousCohomology 1 (separableMuTopRep L n) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id Gal(SeparableClosure L/L))
    (primitiveRootKummerTrivialIso L n hζ).hom 1 (integralCharacterClass c)

variable (K : Type u) [Field K] [CharZero K] (n : ℕ+)

local notation "q" => (n : ℕ)
local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "H[" U "]" => ContinuousH1ZMod (p := q) (G := U)

local instance markedIntegralKummerIsTopologicalGroup : IsTopologicalGroup Γ :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K Ω))

noncomputable local instance (E : IntermediateField K Ω) : Algebra E (SeparableClosure E) :=
  (separableClosure E (AlgebraicClosure E)).algebra

@[reducible] noncomputable local instance markedIntegralStageSMul (E : IntermediateField K Ω) :
    SMul E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra.toSMul

omit [CharZero K] in
/-- The actual fixed-field comparison transports the conjugation formula for
these same two normalized Kummer characters, evaluated at an arbitrary element
of the original open subgroup. The closure lift is constructed internally. -/
private theorem fixedFieldIntegralKummerCharacters_conjugation
    (U : OpenNormalSubgroup Γ) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [Normal K E]
    (hFix : E.fixingSubgroup = U.toSubgroup) (hpE : (q : E) ≠ 0)
    {ζE : E} (hζE : IsPrimitiveRoot ζE q) (g : Γ) (u : ZMod q)
    (hAct : g (ζE : Ω) = (ζE : Ω) ^ u.val) (a : Eˣ)
    (c d : ContinuousH1ZMod (p := q) (G := Gal(SeparableClosure E/E)))
    (hc : integralPrimitiveKummerClass E n hζE c =
      separableKummerH1Class E n hpE a)
    (hd : integralPrimitiveKummerClass E n hζE d =
      separableKummerH1Class E n hpE
        (Units.map (AlgEquiv.restrictNormalHom E g).toRingEquiv.toMonoidHom a)) :
    let f := fixedFieldAbsoluteEquiv K U.toOpenSubgroup E hFix
    ∀ x : U.toOpenSubgroup,
      d (Additive.ofMul (f.symm x)) =
        u * c (Additive.ofMul (f.symm (MulAut.conjNormal g⁻¹ x))) := by
  intro f x
  have hConjugationRaw := FixedFieldConjugation.exists_fixedFieldConjugationLift K U E hFix g
  obtain ⟨l, hl, hConjugation⟩ := hConjugationRaw
  let τ := (AlgEquiv.restrictNormalHom E g).toRingEquiv
  have hτ : τ ζE = ζE ^ u.val := by
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_apply E g ζE).trans hAct
  have hCharacter := integralKummerCharacter_conjugation E n hpE hζE τ l hl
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
private theorem h1RestrictionEquiv_sectionAction_of_pointwise (m : ℕ)
    {G₀ G₁ : Type u} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [Group G₁] [TopologicalSpace G₁]
    {T₀ : Type v} [Group T₀] [TopologicalSpace T₀]
    (π : G₀ →ₜ* T₀) (s : T₀ →ₜ* G₀) (hs : π.comp s = ContinuousMonoidHom.id T₀)
    (J : Subgroup T₀) [J.Normal] (f : G₁ ≃ₜ* J.comap π.toMonoidHom)
    (t : T₀) (a : ZMod m)
    (c d : ContinuousH1ZMod (p := m) (G := G₁))
    (h : ∀ x : J.comap π.toMonoidHom,
      d (Additive.ofMul (f.symm x)) =
        a * c (Additive.ofMul (f.symm (MulAut.conjNormal (s t)⁻¹ x)))) :
    h1RestrictionEquiv (p := m) f d = a •
      sectionConjugationH1 m π s hs J (QuotientGroup.mk' J t)
        (h1RestrictionEquiv (p := m) f c) := by
  apply ContinuousAddMonoidHom.ext
  intro x
  have hInv : (s t)⁻¹ = s t⁻¹ := (map_inv s t).symm
  have hArg := congrArg (fun g : G₀ => f.symm (MulAut.conjNormal g x.toMul)) hInv
  have hValue := (h x.toMul).trans
    (congrArg (fun g : G₁ => a * c (Additive.ofMul g)) hArg)
  let ev : ContinuousH1ZMod (p := m) (G := J.comap π.toMonoidHom) →+ ZMod m :=
    { toFun := fun c => c x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hSmul := ZMod.map_smul ev a
    (sectionConjugationH1 m π s hs J (QuotientGroup.mk' J t) (h1RestrictionEquiv (p := m) f c))
  have hSection := sectionConjugationH1_apply m π s hs J t
    (h1RestrictionEquiv (p := m) f c) x.toMul
  exact hValue.trans (hSmul.trans (congrArg (fun z : ZMod m => a * z) hSection)).symm

/-- The actual normalized Kummer equivalence respects the original finite tame
quotient action. Both the fixed field and the Kummer and quotient equivalences
are the supplied values; this calculation constructs no replacements for them. -/
private theorem fixedFieldIntegralKummerPowerClass_action
    {T : Type v} [Group T] [TopologicalSpace T]
    (π : Γ →ₜ* T) (s : T →ₜ* Γ) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* (ZMod q)ˣ) (hJ : J.toSubgroup ≤ χ.ker)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E]
    (hFix : E.fixingSubgroup = (markedPreimage π J).toSubgroup)
    {ζE : E} (hζE : IsPrimitiveRoot ζE q)
    (hAct : ∀ g : Γ, g (ζE : Ω) = (ζE : Ω) ^ (↑(χ (π g)) : ZMod q).val)
    (gE : (T ⧸ J.toSubgroup) ≃* Gal(E/K))
    (hgE : ∀ t : T, gE (QuotientGroup.mk' J.toSubgroup t) =
      AlgEquiv.restrictNormalHom E (s t)) :
    let U := (markedPreimage π J).toOpenSubgroup
    let : Module (ZMod q) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
    let f := fixedFieldAbsoluteEquiv K U E hFix
    ∀ (eE : Additive (PowerClassGroup E n) ≃ₗ[ZMod q] H[Gal(SeparableClosure E/E)]),
      (∀ a : Eˣ, integralPrimitiveKummerClass E n hζE
        (eE (Additive.ofMul (powerClass E n a))) =
          separableKummerH1Class E n
            (Nat.cast_ne_zero.mpr n.pos.ne') a) →
      let e := eE.trans (h1RestrictionEquiv (p := q) f)
      ∀ δ x, e (powerClassRepresentation K E n (gE δ) x) =
        (↑(QuotientGroup.lift J.toSubgroup χ hJ δ) : ZMod q) •
          sectionConjugationH1 q π s hs J.toSubgroup δ (e x) := by
  intro U instPower f eE heE e δ x
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  let : IsTopologicalGroup Gal(SeparableClosure E/E) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp E (SeparableClosure E)))
  have hpE : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  have hDeltaRaw := QuotientGroup.mk'_surjective J.toSubgroup δ
  obtain ⟨t, rfl⟩ := hDeltaRaw
  have hUnitRaw := QuotientGroup.mk'_surjective
    ((powMonoidHom q : Eˣ →* Eˣ).range) x.toMul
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
  have hRootAction : (s t) (ζE : Ω) = (ζE : Ω) ^ (↑(χ t) : ZMod q).val :=
    (hAct (s t)).trans
      (congrArg (fun u : T => (ζE : Ω) ^ (↑(χ u) : ZMod q).val) hs')
  have hPointwise := fixedFieldIntegralKummerCharacters_conjugation K n
    (markedPreimage π J) E hFix hpE hζE (s t) (χ t : ZMod q) hRootAction a
    (eE (Additive.ofMul (powerClass E n a)))
    (eE (Additive.ofMul (powerClass E n (Units.map τ.toMonoidHom a))))
    (heE a) (heE (Units.map τ.toMonoidHom a))
  have hAction := h1RestrictionEquiv_sectionAction_of_pointwise q
    (G₀ := Γ) (G₁ := Gal(SeparableClosure E/E)) π s hs J.toSubgroup f t (χ t : ZMod q)
    (eE (Additive.ofMul (powerClass E n a)))
    (eE (Additive.ofMul (powerClass E n (Units.map τ.toMonoidHom a)))) hPointwise
  exact hAction

/-- In the chosen primitive-root coordinate, power classes correspond to the
characters of the original open preimage. The quotient acts through its actual
fixed-field automorphisms with the cyclotomic twist on the character side. -/
theorem exists_markedIntegralKummerPowerClassEquiv {T : Type v} [Group T] [TopologicalSpace T]
    (π : Γ →ₜ* T) (s : T →ₜ* Γ) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* (ZMod q)ˣ) (hJ : J.toSubgroup ≤ χ.ker)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ q)
    (hAct : ∀ g : Γ, g ζ = ζ ^ ((χ (π g) : (ZMod q)ˣ) : ZMod q).val) :
    let U := (markedPreimage π J).toOpenSubgroup
    let E := IntermediateField.fixedField U.toSubgroup
    let A := sectionConjugationH1 q π s hs J.toSubgroup
    let _ : Module (ZMod q) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
    ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional K E := hFinite
      let f := fixedFieldAbsoluteEquiv K U E hFix
      ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE q) (gE : (T ⧸ J.toSubgroup) ≃* Gal(E/K))
        (e : Additive (PowerClassGroup E n) ≃ₗ[ZMod q] H[U]),
        (ζE : Ω) = ζ ∧
        (∀ t : T, gE (QuotientGroup.mk' J.toSubgroup t) =
          AlgEquiv.restrictNormalHom E (s t)) ∧
        (∀ a : Eˣ, integralPrimitiveKummerClass E n hζE
          (continuousH1ZModRestriction (p := q) (ContinuousMonoidHom.ofClass f)
            (e (Additive.ofMul (powerClass E n a)))) =
          separableKummerH1Class E n (Nat.cast_ne_zero.mpr n.pos.ne') a) ∧
        ∀ δ x, e (powerClassRepresentation K E n (gE δ) x) =
          (↑(QuotientGroup.lift J.toSubgroup χ hJ δ) : ZMod q) • (A δ) (e x) := by
  intro U E A instPower hFinite hFix instFinite f
  have hFixed (g : U) : (g : Γ) ζ = ζ := by
    have hg : χ (π (g : Γ)) = 1 := MonoidHom.mem_ker.mp (hJ g.property)
    rw [hAct, hg, Units.val_one, ZMod.val_one_eq_one_mod, hζ.eq_orderOf,
      pow_mod_orderOf, pow_one]
  have hMem : ζ ∈ E :=
    (IntermediateField.mem_fixedField_iff U.toSubgroup ζ).mpr
      (fun σ hσ => hFixed ⟨σ, hσ⟩)
  let ζE : E := ⟨ζ, hMem⟩
  have hζE : IsPrimitiveRoot ζE q :=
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
  have hpE : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  have hKummerRaw := exists_integralKummerPowerClassCharacterEquiv E n hpE (ζ := ζE) hζE
  obtain ⟨eE, heE⟩ := hKummerRaw
  let kE : Additive (PowerClassGroup E n) ≃ₗ[ZMod q] H[Gal(SeparableClosure E/E)] := eE
  let e := kE.trans (h1RestrictionEquiv f)
  refine ⟨ζE, hζE, gE, e, hζVal, hgE, ?_, ?_⟩
  · intro a
    have he : continuousH1ZModRestriction (p := q) (ContinuousMonoidHom.ofClass f)
        (e (Additive.ofMul (powerClass E n a))) = eE (Additive.ofMul (powerClass E n a)) := by
      apply ContinuousAddMonoidHom.ext
      intro x
      change eE (Additive.ofMul (powerClass E n a)) (Additive.ofMul (f.symm (f x.toMul))) = _
      exact congrArg (fun g : Gal(SeparableClosure E/E) =>
        eE (Additive.ofMul (powerClass E n a)) (Additive.ofMul g))
          (f.symm_apply_apply x.toMul)
    exact (congrArg (integralPrimitiveKummerClass E n hζE) he).trans (heE a)
  · have hRootAction (g : Γ) :
        g (ζE : Ω) = (ζE : Ω) ^ (↑(χ (π g)) : ZMod q).val :=
      (congrArg (fun z : Ω => g z) hζVal).trans
        ((hAct g).trans
          (congrArg (fun z : Ω => z ^ (↑(χ (π g)) : ZMod q).val) hζVal.symm))
    have hAction := fixedFieldIntegralKummerPowerClass_action K n π s hs J χ hJ E hFix
      hζE hRootAction gE hgE eE heE
    exact hAction

end JannsenWingberg.Arithmetic
