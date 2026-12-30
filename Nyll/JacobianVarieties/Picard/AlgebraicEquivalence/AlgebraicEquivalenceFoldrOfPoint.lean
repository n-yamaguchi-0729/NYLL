/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.IdealPowerSumEulerCharacteristic
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveTwoAffineCoverMem
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily

/-! # Algebraic equivalence of products of point twists -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.BalancedPointFold.RTwist

open AlgebraicGeometry.Scheme.IdealSheafData (topModuleIso topInvModuleIso)

variable {X : Scheme.{u}}

section Fold

variable {ι : Type*}

/-- Twist by the signed multiplicity of a single ideal. -/
abbrev twistStep (K : ι → X.IdealSheafData) (pos neg : ι → ℕ) (i : ι) (M : X.Modules) : X.Modules :=
  (K i ^ pos i).invModule ⊗ (K i ^ neg i).module ⊗ M


/-- Lift compatible comparisons between two sequences of operations. -/
def foldIso (A B : ι → X.Modules → X.Modules)
    (step : ∀ i {M N : X.Modules}, (M ≅ N) → (A i M ≅ B i N))
    (l : List ι) {M N : X.Modules} (e : M ≅ N) : l.foldr A M ≅ l.foldr B N :=
  List.rec (motive := fun t => t.foldr A M ≅ t.foldr B N) e (fun i _ h => step i h) l

/-- Transport an isomorphism through a list of twists. -/
def foldrTwistCongr (K : ι → X.IdealSheafData) (pos neg : ι → ℕ)
    (l : List ι) {M M' : X.Modules} (e : M ≅ M') :
    l.foldr (twistStep K pos neg) M ≅ l.foldr (twistStep K pos neg) M' :=
  foldIso (twistStep K pos neg) (twistStep K pos neg) (fun i => fun {_P _Q} h =>
    Iso.refl (K i ^ pos i).invModule ⊗ᵢ (Iso.refl (K i ^ neg i).module ⊗ᵢ h)) l e

theorem top_pow (n : ℕ) : (⊤ : X.IdealSheafData) ^ n = ⊤ :=
  (congrArg (· ^ n) Scheme.IdealSheafData.one_eq_top.symm).trans
    ((one_pow n).trans Scheme.IdealSheafData.one_eq_top)

theorem isInvertible_foldrTwist (K : ι → X.IdealSheafData) (pos neg : ι → ℕ)
    (hK : ∀ i, (K i).IsInvertible) (l : List ι) {M : X.Modules}
    (h : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.IsInvertible (l.foldr (twistStep K pos neg) M) :=
  List.rec (motive := fun t => Scheme.Modules.IsInvertible (t.foldr (twistStep K pos neg) M))
    h (fun i _ ih => ((hK i).pow (pos i)).isInvertible_invModule.tensor
      (((hK i).pow (neg i)).isInvertible_module.tensor ih)) l

end Fold

/-- Twisting by the unit ideal preserves the module. -/
def twistStepTopIso {ι : Type*} (K : ι → X.IdealSheafData) (pos neg : ι → ℕ) (i : ι) (hi : K i = ⊤)
    {M M' : X.Modules} (e : M ≅ M') : twistStep K pos neg i M ≅ M' := by
  unfold twistStep
  rw [hi, top_pow, top_pow]
  exact (topInvModuleIso ⊗ᵢ (topModuleIso ⊗ᵢ e)) ≪≫ λ_ _ ≪≫ λ_ _

/-- An equality of ideals induces an isomorphism of twists. -/
def twistStepCongr {ι : Type*} (K K' : ι → X.IdealSheafData) (pos neg : ι → ℕ) (i : ι)
    (hi : K i = K' i)
    {M M' : X.Modules} (e : M ≅ M') : twistStep K pos neg i M ≅ twistStep K' pos neg i M' := by
  unfold twistStep
  rw [hi]
  exact whiskerLeftIso _ (whiskerLeftIso _ e)

/-- Omit the twists corresponding to unit ideals. -/
def foldrTwistSelectIso {ι : Type*} (keep : ι → Prop) [DecidablePred keep]
    (K K' : ι → X.IdealSheafData) (pos neg : ι → ℕ)
    (h₁ : ∀ i, keep i → K i = K' i) (h₂ : ∀ i, ¬ keep i → K i = ⊤)
    (l : List ι) {M M' : X.Modules} (e : M ≅ M') :
    l.foldr (twistStep K pos neg) M ≅
      l.foldr (fun i N => if keep i then twistStep K' pos neg i N else N) M' := by
  refine foldIso _ _ ?_ l e
  intro i P Q h
  by_cases w : keep i
  · rw [ite_eq_left w]
    exact twistStepCongr K K' pos neg i (h₁ i w) h
  · rw [ite_eq_right w]
    exact twistStepTopIso K pos neg i (h₂ i w) h

/-- Restrict both the twist and its degree to the selected positions of a list. -/
theorem selectTerms {ι : Type*} (keep : ι → Prop) [DecidablePred keep]
    (A : ι → X.Modules → X.Modules) (M : X.Modules) (d : ι → ℤ) (l : List ι) :
    let r := l.foldr (fun i t => if keep i then i :: t else t) []
    r.foldr A M = l.foldr (fun i P => if keep i then A i P else P) M ∧
      (r.map d).sum = (l.map fun i => if keep i then d i else 0).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    by_cases p : keep i
    · simp only [List.foldr_cons, ite_eq_left p, List.map_cons, List.sum_cons, ih.1, ih.2, and_self]
    · simp only [List.foldr_cons, ite_eq_right p, List.map_cons, List.sum_cons, zero_add, ih.1,
        ih.2, and_self]

end JacobianVarieties.Picard.Proofs.BalancedPointFold.RTwist

namespace AlgebraicGeometry.RelPicard

open JacobianVarieties.Picard.Proofs.BalancedPointFold.RTwist (twistStep selectTerms)

theorem isAlgEquivZero_foldr_ofPoint_of_sum_filter_eq_zero
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {m : ℕ} (z : Fin m → (Spec (CommRingCat.of k) ⟶ C)) (hz : ∀ i, z i ≫ c = 𝟙 _)
    (keep : Fin m → Prop) [DecidablePred keep] (a b : Fin m → ℕ)
    (hdeg : (∑ i ∈ Finset.univ.filter keep, ((a i : ℤ) - (b i : ℤ))) = 0) :
    IsAlgEquivZero (pullback.snd c (𝟙 (Spec (CommRingCat.of k))))
      ((List.finRange m).foldr
        (fun i M => if keep i then
          ((RelEffCartierDiv.ofPoint c (z i) (hz i)).I ^ (a i)).invModule ⊗
            ((RelEffCartierDiv.ofPoint c (z i) (hz i)).I ^ (b i)).module ⊗ M
          else M)
        (𝟙_ (pullback c (𝟙 (Spec (CommRingCat.of k)))).Modules)) := by
  let X := pullback c (𝟙 (Spec (.of k)))
  let x := pullback.snd c (𝟙 (Spec (.of k)))
  have : IsIntegral X :=
    SmoothProperCurve.isIntegral_pullback_Spec_field (c := c) (𝟙 (Spec (.of k)))
  have : SmoothOfRelativeDimension 1 x := SmoothOfRelativeDimension.pullback_snd 1 c _
  obtain ⟨V, -⟩ := SmoothProperCurve.exists_twoAffineOpenCover_mem_of_isAlgClosed k x
    (Classical.arbitrary X)
  let D (i : Fin m) := RelEffCartierDiv.ofPoint c (z i) (hz i)
  let I (i : Fin m) := (D i).I
  have deg (i : Fin m) : Scheme.IdealSheafData.HasEulerDegree (𝟙 X) x V (I i) 1 := by
    refine (D i).isInvertible_I.hasEulerDegree (𝟙 X) x V (d := 1) ?_ ?_ ?_
    · rw [Scheme.IdealSheafData.comap_id]
      exact (D i).isInvertible_I
    · rw [Scheme.IdealSheafData.comap_id]
      exact (D i).isFinite
    · rw [Scheme.IdealSheafData.comap_id]
      exact (D i).finrank_eq
  let l := (List.finRange m).foldr (fun i t => if keep i then i :: t else t) []
  let L := l.foldr (twistStep I a b) (𝟙_ X.Modules)
  have cmp := selectTerms keep (twistStep I a b) (𝟙_ X.Modules) (fun i => (a i : ℤ) - b i)
    (List.finRange m)
  have sum : (l.map (fun i => ((a i : ℤ) - b i) * 1)).sum = 0 := by
    simp only [mul_one]
    rw [cmp.2, ← List.ofFn_eq_map, List.sum_ofFn, ← Finset.sum_filter]
    exact hdeg
  have calcL := Scheme.IdealSheafData.HasEulerDegree.fold I (fun _ => 1) deg a b
    (Scheme.Modules.IsInvertible.unit X) l
  have zero : IsAlgEquivZero x L := by
    apply (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k x L calcL.1 V).mpr
    change V.eulerNumber x L = V.eulerNumber x (𝟙_ X.Modules)
    have eq := calcL.2
    rw [sum, add_zero] at eq
    exact (V.eulerNumber_iso x ((Scheme.Modules.pullbackId X).app L)).symm.trans
      (eq.trans (V.eulerNumber_iso x ((Scheme.Modules.pullbackId X).app _)))
  exact zero.of_iso (eqToIso cmp.1)

end AlgebraicGeometry.RelPicard
