/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleNotMemLinearIndependentSmulMemSpan
public import Nyll.SchemeTheory.Modules.Tensor.BaseChangeSectionsLinearEquivPushforwardTensorUnit
public import Nyll.SchemeTheory.Modules.Frames.BasisMapEqIsAffineOpen
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank

import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Basis
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Localization

/-! # Principal refinements with compatible bases

Stacks computes the rank at every prime of the module on an affine chart.
A semilocal basis then trivializes the sheaf near any finite set of points.
To retain an affine cover of the curve, shrink each chart around the
complement of the other, keeping a chosen point to ensure nonemptiness.
-/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open scoped TensorProduct
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- The span inclusion becomes an isomorphism after flat extension if its
cokernel is killed by an element which becomes a unit. -/
private theorem span_iso {A P : Type u} [CommRing A] [AddCommGroup P] [Module A P]
    (N : Submodule A P) (f : A) (kill : ∀ m, f • m ∈ N)
    (B : Type u) [CommRing B] [Algebra A B] [Module.Flat A B]
    (unit : IsUnit (algebraMap A B f)) :
    Function.Bijective (N.subtype.baseChange B) := by
  constructor
  · rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype
  · obtain ⟨c, hc⟩ := unit.exists_right_inv
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨_, map_add _ x' y'⟩
    | tmul b m =>
      refine ⟨(c * b) ⊗ₜ[A] (⟨f • m, kill m⟩ : N), ?_⟩
      rw [LinearMap.baseChange_tmul]
      change (c * b) ⊗ₜ[A] (f • m) = b ⊗ₜ[A] m
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← mul_assoc, hc, one_mul]

variable {X : Scheme.{u}}

section Frames

variable (M : X.Modules) [M.IsQuasicoherent] (d : ℕ)

private def Framed (U : X.Opens) : Prop :=
  ∃ e : Fin d → Γ(M, U), ∀ (W : X.Opens) (h : W ≤ U),
    ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE h).op (e i)

private theorem extend_basis {U : X.Opens} (hu : IsAffineOpen U)
    (b : Module.Basis (Fin d) Γ(X, U) Γ(M, U)) : Framed M d U := by
  refine ⟨b, Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen M b ?_⟩
  intro W h hw
  let := algebraOfLE X h
  let e := baseChangeEquiv M hw hu h
  refine ⟨(b.baseChange Γ(X, W)).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact baseChangeEquiv_one_tmul M hw hu h (b i)

private theorem make_frame {U : X.Opens} (hu : IsAffineOpen U) (f : Γ(X, U))
    (v : Fin d → Γ(M, U)) (ind : LinearIndependent Γ(X, U) v)
    (kill : ∀ m, f • m ∈ Submodule.span Γ(X, U) (Set.range v)) :
    Framed M d (X.basicOpen f) := by
  let W := X.basicOpen f
  have hw : IsAffineOpen W := hu.basicOpen f
  have h : W ≤ U := X.basicOpen_le f
  let := algebraOfLE X h
  have : Module.Flat Γ(X, U) Γ(X, W) := Scheme.Hom.flat_appLE (𝟙 X) hu hw h
  let N := Submodule.span Γ(X, U) (Set.range v)
  have unit : IsUnit (algebraMap Γ(X, U) Γ(X, W) f) :=
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
  let eq := LinearEquiv.ofBijective _ (span_iso N f kill Γ(X, W) unit)
  let b := (Module.Basis.span ind).baseChange Γ(X, W)
  exact extend_basis M d hw (b.map (eq.trans (baseChangeEquiv M hw hu h)))

variable [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M d]

private theorem shrink [IsIntegral X] {U : X.Opens} (hu : IsAffineOpen U)
    {S : Set X} (fin : S.Finite) (ne : S.Nonempty) (sub : S ⊆ U) :
    ∃ f : Γ(X, U), S ⊆ X.basicOpen f ∧ Framed M d (X.basicOpen f) := by
  classical
  let : Nonempty U := ⟨⟨ne.choose, sub ne.choose_spec⟩⟩
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U
  let : Fintype S := fin.fintype
  let prime (x : S) := hu.primeIdealOf ⟨x, sub x.property⟩
  choose maximal maxprop le using fun x : S =>
    Ideal.exists_le_maximal _ (prime x).isPrime.ne_top
  let T := Finset.univ.image maximal
  have max (p : Ideal Γ(X, U)) (hp : p ∈ T) : p.IsMaximal := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact maxprop x
  have mem (x : S) : maximal x ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hit : T.Nonempty := ⟨_, mem ⟨ne.choose, ne.choose_spec⟩⟩
  have := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M d
  obtain ⟨finite, projective⟩ :=
    AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections M ⟨U, hu⟩
  have : Module.Flat Γ(X, U) Γ(M, U) := Module.Flat.of_projective
  have fibre (K : Type u) [Field K] [Algebra Γ(X, U) K] :
      Module.finrank K (K ⊗[Γ(X, U)] Γ(M, U)) = d := by
    let q : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
    have h := Module.rankAtStalk_baseChange (R := Γ(X, U)) (M := Γ(M, U)) q
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    exact h.trans (AlgebraicGeometry.SheafOfModules.rankAtStalk_sections M d ⟨U, hu⟩ _)
  obtain ⟨f, v, avoid, ind, kill⟩ :=
    Module.exists_forall_notMem_and_linearIndependent_and_smul_mem_span_of_finrank_baseChange_eq
      (P := Γ(M, U)) d T max hit fibre
  refine ⟨f, ?_, make_frame M d hu f v ind kill⟩
  intro x hx
  let y : S := ⟨x, hx⟩
  have basic : prime y ∈ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.mem_basicOpen _ _).mpr fun h => avoid _ (mem y) (le y h)
  rw [← hu.fromSpec_preimage_basicOpen] at basic
  have img : hu.fromSpec (hu.primeIdealOf ⟨x, sub hx⟩) ∈ X.basicOpen f := basic
  rwa [hu.fromSpec_primeIdealOf] at img

/-- Shrink the first chart while preserving the second. The finite set can
contain nonclosed points because the semilocal basis also works at their
generalizations. -/
private theorem shrink_pair [IsIntegral X]
    (curve : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    {U V : X.Opens} (hu : IsAffineOpen U) (x : (U : Set X).Nonempty)
    (y : (V : Set X).Nonempty) (cover : U ⊔ V = ⊤) :
    ∃ f : Γ(X, U), X.basicOpen f ⊔ V = ⊤ ∧ (X.basicOpen f : Set X).Nonempty ∧
      Framed M d (X.basicOpen f) := by
  have finite := curve _ V.isOpen.isClosed_compl
    (fun eq => (show y.choose ∈ (V : Set X)ᶜ by rw [eq]; trivial) y.choose_spec)
  let S := insert x.choose (V : Set X)ᶜ
  have sub : S ⊆ U := by
    rintro z (rfl | hz)
    · exact x.choose_spec
    exact Or.resolve_right (Opens.mem_sup.mp (show z ∈ U ⊔ V by rw [cover]; trivial)) hz
  obtain ⟨f, h, frame⟩ := shrink M d hu (finite.insert x.choose) (Set.insert_nonempty _ _) sub
  refine ⟨f, top_unique ?_, ⟨_, h (Set.mem_insert _ _)⟩, frame⟩
  intro z _
  by_cases hz : z ∈ V
  · exact Opens.mem_sup.mpr (Or.inr hz)
  exact Opens.mem_sup.mpr (Or.inl (h (Set.mem_insert_of_mem _ hz)))

end Frames

private theorem affine_intersection (V : X.TwoAffineOpenCover)
    (a : Γ(X, V.U0)) (b : Γ(X, V.U1)) : IsAffineOpen (X.basicOpen a ⊓ X.basicOpen b) := by
  let r := X.presheaf.map (homOfLE (inf_le_left : V.U0 ⊓ V.U1 ≤ V.U0)).op a
  let s := X.presheaf.map (homOfLE (inf_le_right : V.U0 ⊓ V.U1 ≤ V.U1)).op b
  have eq : X.basicOpen (r * s) = X.basicOpen a ⊓ X.basicOpen b := by
    unfold r s
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_res, Scheme.basicOpen_res,
      inf_inf_inf_comm, inf_idem,
        inf_eq_right.mpr (inf_le_inf (X.basicOpen_le a) (X.basicOpen_le b))]
  exact eq ▸ V.isAffineOpen_inf.basicOpen (r * s)

theorem exists_basicOpen_refinement_basis_pushforward
    {X Y : Scheme.{u}} (π : Y ⟶ X) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ x : X, π.finrank x = d)
    [IsIntegral X]
    (hX : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    (𝒱 : X.TwoAffineOpenCover) (h₀ : (𝒱.U0 : Set X).Nonempty) (h₁ : (𝒱.U1 : Set X).Nonempty) :
    ∃ (f₀ : Γ(X, 𝒱.U0)) (f₁ : Γ(X, 𝒱.U1)) (𝒱' : X.TwoAffineOpenCover),
      𝒱'.U0 = X.basicOpen f₀ ∧ 𝒱'.U1 = X.basicOpen f₁ ∧
      (∃ e : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), 𝒱'.U0),
        ∀ (W : X.Opens) (hW : W ≤ 𝒱'.U0),
          ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules),
            W),
            ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE
              hW).op (e i)) ∧
      (∃ e : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), 𝒱'.U1),
        ∀ (W : X.Opens) (hW : W ≤ 𝒱'.U1),
          ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules),
            W),
            ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE
              hW).op (e i)) := by
  let F := (Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)
  have : (𝟙_ Y.Modules).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit (R := Y.ringCatSheaf)
  have : F.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom π _
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F d :=
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq π d).mpr
      hd).toIsFiniteLocallyFreeOfRank
  obtain ⟨a, cover, ne, left⟩ := shrink_pair F d hX 𝒱.isAffineOpen_U0 h₀ h₁ 𝒱.sup_eq_top
  obtain ⟨b, cover', _, right⟩ := shrink_pair F d hX 𝒱.isAffineOpen_U1 h₁ ne
    ((sup_comm _ _).trans cover)
  exact ⟨a, b, ⟨_, _, 𝒱.isAffineOpen_U0.basicOpen a, 𝒱.isAffineOpen_U1.basicOpen b,
    (sup_comm _ _).trans cover', affine_intersection 𝒱 a b⟩, rfl, rfl, left, right⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

end
