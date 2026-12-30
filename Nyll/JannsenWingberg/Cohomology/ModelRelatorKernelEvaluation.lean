/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.H2KernelCharacterQuotient
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Presentation.RelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
import Nyll.JannsenWingberg.Lifting.RelatorCharacter

/-! # Evaluation on the actual model relator conjugates -/

@[expose] public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

/-- The original kernel and the kernel after restriction to the same open
tame preimage have the same elements and topology. -/
def kernelEquivMarkedRestriction
    {E G T : Type*} [Group E] [TopologicalSpace E]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    (q : E →ₜ* G) (π : G →ₜ* T) (J : OpenNormalSubgroup T)
    (N : Subgroup E) (hN : q.toMonoidHom.ker = N) :
    N ≃ₜ* (markedRestriction (πE := π.comp q) (πG := π) q rfl J).toMonoidHom.ker where
  toFun n := by
    have hn : q (n : E) = 1 := MonoidHom.mem_ker.mp (hN.symm ▸ n.property)
    let u : markedPreimage (π.comp q) J := ⟨n.val, by
      change π (q (n : E)) ∈ (J : Subgroup T)
      rw [hn, map_one]
      exact (J : Subgroup T).one_mem⟩
    exact ⟨u, MonoidHom.mem_ker.mpr (Subtype.ext hn)⟩
  invFun n := by
    have hn : q (n.val : E) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp n.property)
    exact ⟨n.val.val, hN ▸ MonoidHom.mem_ker.mpr hn⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private theorem markedRelatorKernelCharacter_ext
    (Q : ℕ) {E G T I : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    (q : E →ₜ* G) (π : G →ₜ* T) (J : OpenNormalSubgroup T) (r : E)
    (hN : q.toMonoidHom.ker = closedNormalClosure ({r} : Set E)) (z : I → E)
    (hcoset : ∀ x : E, ∃ u : (markedPreimage (π.comp q) J : Subgroup E),
      ∃ i : I, x = u.val * z i)
    (χ ψ : invariantKernelCharacters Q
      (markedRestriction (πE := π.comp q) (πG := π) q rfl J).toMonoidHom.ker)
    (hEval : ∀ i : I,
      χ.val (Additive.ofMul (kernelEquivMarkedRestriction q π J _ hN
        (MulAut.conjNormal (z i) ⟨r, subset_closedNormalClosure _ rfl⟩))) =
      ψ.val (Additive.ofMul (kernelEquivMarkedRestriction q π J _ hN
        (MulAut.conjNormal (z i) ⟨r, subset_closedNormalClosure _ rfl⟩)))) : χ = ψ := by
  let N := closedNormalClosure ({r} : Set E)
  let e := kernelEquivMarkedRestriction q π J N hN
  let f := markedRestriction (πE := π.comp q) (πG := π) q rfl J
  let V := markedPreimage (π.comp q) J
  let eHom : N →ₜ* f.toMonoidHom.ker := ContinuousMonoidHom.ofClass e
  let c (a : invariantKernelCharacters Q f.toMonoidHom.ker) :=
    (characterOfH1 a.val).comp eHom
  have hinv (a : invariantKernelCharacters Q f.toMonoidHom.ker)
      (u : (V : Subgroup E)) (n : N) :
      c a (MulAut.conjNormal (u : E) n) = c a n := by
    apply Multiplicative.toAdd.injective
    exact a.property u (e n)
  have hc : c χ = c ψ :=
    invariant_character_eq_of_relator_conjugates r (V : Subgroup E) z hcoset
      (c χ) (c ψ) (hinv χ) (hinv ψ) (fun i => congrArg Multiplicative.ofAdd (hEval i))
  apply Subtype.ext
  ext n
  obtain ⟨m, hm⟩ := e.surjective n.toMul
  have h := congrArg Multiplicative.toAdd (DFunLike.congr_fun hc m)
  change χ.val (Additive.ofMul (e m)) = ψ.val (Additive.ofMul (e m)) at h
  rw [hm] at h
  exact h

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)

local notation "q" => fromRelativeFree p h
local notation "π" => tameProjection p h
local notation "πF" => ContinuousMonoidHom.comp (tameProjection p h) (fromRelativeFree p h)
local notation "r" => ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)
local notation "N" => closedNormalClosure ({r} : Set (RelativeFree p))
local notation "fJ" J => markedRestriction (πE := πF) (πG := π) q rfl J

variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

private theorem relativeTameSection_rightInverse (t : (TamePresentation.Carrier p)) :
    π (q (relativeTameSection p t)) = t := by
  have e : ContinuousMonoidHom.comp πF (relativeTameSection p) =
      ContinuousMonoidHom.id (TamePresentation.Carrier p) := by
    apply TamePresentation.hom_ext
    · change π (q (relativeTameSection p (TamePresentation.sigma p))) = TamePresentation.sigma p
      rw [relativeTameSection_sigma]
      exact tameProjection_frobenius p h
    · change π (q (relativeTameSection p (TamePresentation.tau p))) = TamePresentation.tau p
      rw [relativeTameSection_tau]
      exact tameProjection_inertia p h
  exact DFunLike.congr_fun e t

/-- Restricting to the open tame preimages preserves the original relation kernel. -/
def relatorKernelEquiv : N ≃ₜ* (fJ J).toMonoidHom.ker :=
  kernelEquivMarkedRestriction q π J N (fromRelativeFree_ker p h)

/-- The kernel identification sends a relation element to the same element in the ambient group. -/
@[simp] theorem relatorKernelEquiv_coe (n : N) :
    ((relatorKernelEquiv p h J n).val : RelativeFree p) = n.val := rfl

variable (s : (TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p))) →
  TamePresentation.Carrier p)

local notation "e" => relatorKernelEquiv p h J
local notation "z" δ => relativeTameSection p (s δ)
local notation "rN" => (Subtype.mk r (subset_closedNormalClosure _ (Set.mem_singleton r)) : N)
local notation "K" =>
  invariantKernelCharacters p (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (fJ J)))

/-- Evaluate invariant characters on conjugates of the one relative wild relator. -/
def relatorKernelEvaluation : K →ₗ[ZMod p]
    ((TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p))) → ZMod p) :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun χ δ => χ.val (Additive.ofMul (e (MulAut.conjNormal (z δ) rN)))
      map_zero' := funext fun _ => rfl
      map_add' := fun _ _ => funext fun _ => rfl }

/-- Each coordinate is the value on the conjugate by the marked lift of the chosen tame
representative. -/
@[simp] theorem relatorKernelEvaluation_apply (χ : K)
    (δ : TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p))) :
    relatorKernelEvaluation p h J s χ δ =
      χ.val (Additive.ofMul (e (MulAut.conjNormal (z δ) rN))) :=
  rfl

/-- The actual kernel characters are determined by these tame-indexed relator conjugates. -/
theorem relatorKernelEvaluation_injective (hs : Function.RightInverse s (quotientProj J)) :
    Function.Injective (relatorKernelEvaluation p h J s) := by
  intro χ ψ hχψ
  let V := markedPreimage πF J
  have hcoset (x : RelativeFree p) :
      ∃ u : (V : Subgroup (RelativeFree p)), ∃ δ, x = (u : RelativeFree p) * z δ := by
    let d := (quotientProj J).comp πF
    let δ := d x
    have hd : d (z δ) = d x := by
      change quotientProj J (π (q (relativeTameSection p (s δ)))) = _
      rw [relativeTameSection_rightInverse, hs δ]
    have hu : x * (z δ)⁻¹ ∈ (V : Subgroup (RelativeFree p)) := by
      change πF (x * (z δ)⁻¹) ∈ (J : Subgroup (TamePresentation.Carrier p))
      apply quotientProj_eq_one_iff.mp
      change d (x * (z δ)⁻¹) = 1
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    exact ⟨⟨x * (z δ)⁻¹, hu⟩, δ, (inv_mul_cancel_right _ _).symm⟩
  exact markedRelatorKernelCharacter_ext p q π J r (fromRelativeFree_ker p h)
    (fun δ => z δ) hcoset χ ψ (fun δ => congrFun hχψ δ)

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ProCGroups ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "q" => fromRelativeFree p f n depth g β a b
local notation "π" => tameProjection p f n depth g β a b hf
local notation "πF" => ContinuousMonoidHom.comp π q
local notation "r" => relativeWildRelator p f n depth g β a b
local notation "N" => closedNormalClosure ({r} : Set (RelativeFree p f n))
local notation "fJ" J => markedRestriction (πE := πF) (πG := π) q rfl J

variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

private theorem relativeTameSection_rightInverse (t : T) :
    π (q (relativeTameSection p f n t)) = t := by
  have hGenerator (i : Generator n) :
      q (relativeGenerator p f n i) = generator p f n depth g β a b i :=
    fromRelativeFree_mk p f n depth g β a b _
  have e : ContinuousMonoidHom.comp πF (relativeTameSection p f n) =
      ContinuousMonoidHom.id T := by
    apply TamePresentation.hom_ext
    · change π (q (relativeTameSection p f n (TamePresentation.sigma (p ^ f)))) = _
      rw [relativeTameSection_sigma, hGenerator]
      exact tameProjection_frobenius p f n depth g β a b hf
    · change π (q (relativeTameSection p f n (TamePresentation.tau (p ^ f)))) = _
      rw [relativeTameSection_tau, hGenerator]
      exact tameProjection_inertia p f n depth g β a b hf
  exact DFunLike.congr_fun e t

/-- Restriction to an open tame preimage preserves the same closed normal
kernel generated by the full finite-extension wild relator. -/
def relatorKernelEquiv : N ≃ₜ* (fJ J).toMonoidHom.ker :=
  Model.kernelEquivMarkedRestriction q π J N (fromRelativeFree_ker p f n depth g β a b)

/-- The restricted kernel identification keeps the original relative-free element. -/
@[simp] theorem relatorKernelEquiv_coe (x : N) :
    ((relatorKernelEquiv p f n depth hf g β a b J x).val : RelativeFree p f n) = x.val := rfl

variable (Q : ℕ)
variable (reps : (TamePresentation.Carrier (p ^ f) ⧸
  (J : Subgroup (TamePresentation.Carrier (p ^ f)))) → TamePresentation.Carrier (p ^ f))

local notation "e" => relatorKernelEquiv p f n depth hf g β a b J
local notation "z" δ => relativeTameSection p f n (reps δ)
local notation "rN" => (Subtype.mk r (subset_closedNormalClosure _ rfl) : N)
local notation "K" =>
  invariantKernelCharacters Q (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (fJ J)))

/-- Actual invariant characters of the full relator kernel are evaluated on
the original tame conjugates, with coefficient modulus independent of depth. -/
def relatorKernelEvaluation : K →ₗ[ZMod Q] ((T ⧸ J.toOpenSubgroup.toSubgroup) → ZMod Q) :=
  AddMonoidHom.toZModLinearMap Q
    { toFun := fun χ δ => χ.val (Additive.ofMul (e (MulAut.conjNormal (z δ) rN)))
      map_zero' := funext fun _ => rfl
      map_add' := fun _ _ => funext fun _ => rfl }

/-- Each coordinate reads the same full wild relation at its marked tame conjugate. -/
@[simp] theorem relatorKernelEvaluation_apply (χ : K) (δ : T ⧸ J.toOpenSubgroup.toSubgroup) :
    relatorKernelEvaluation p f n depth hf g β a b J Q reps χ δ =
      χ.val (Additive.ofMul (e (MulAut.conjNormal (z δ) rN))) := rfl

/-- Tame-indexed evaluations determine the actual full relator-kernel character.
The full tame quotient and all finite-extension parameters are retained. -/
theorem relatorKernelEvaluation_injective
    (hReps : Function.RightInverse reps (quotientProj J)) :
    Function.Injective (relatorKernelEvaluation p f n depth hf g β a b J Q reps) := by
  intro χ ψ hχψ
  let V := markedPreimage πF J
  have hcoset (x : RelativeFree p f n) :
      ∃ u : (V : Subgroup (RelativeFree p f n)), ∃ δ, x = u.val * z δ := by
    let d := (quotientProj J).comp πF
    let δ := d x
    have hd : d (z δ) = d x := by
      change quotientProj J (π (q (relativeTameSection p f n (reps δ)))) = _
      rw [relativeTameSection_rightInverse, hReps δ]
    have hu : x * (z δ)⁻¹ ∈ (V : Subgroup (RelativeFree p f n)) := by
      change πF (x * (z δ)⁻¹) ∈ (J : Subgroup T)
      apply quotientProj_eq_one_iff.mp
      change d (x * (z δ)⁻¹) = 1
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    exact ⟨⟨x * (z δ)⁻¹, hu⟩, δ, (inv_mul_cancel_right _ _).symm⟩
  exact Model.markedRelatorKernelCharacter_ext Q q π J r
    (fromRelativeFree_ker p f n depth g β a b) (fun δ => z δ) hcoset χ ψ
      (fun δ => congrFun hχψ δ)

end JannsenWingberg.FiniteExtensionModel

end
