/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler
import StacksFrontier.RingTheory.Smooth.CotangentAtMaximalIdeal

/-!
# Smooth dimension from the cotangent spaces of closed points

The Stacks formula computes the dimension of the fibre of differentials
without any smoothness assumption. On a standard smooth chart that fibre
has dimension equal to the rank of the module of differentials.
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct

namespace SmoothOfClosedPoints

theorem bijective_algebraMap_quotient (k : Type*) {S : Type*} [Field k] [IsAlgClosed k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (m : Ideal S) [m.IsMaximal] :
    Function.Bijective (algebraMap k (S ⧸ m)) :=
  ⟨(algebraMap k (S ⧸ m)).injective, residue_algebraMap_surjective k S m⟩

private theorem chartDimension (k : Type u) {S : Type u} [Field k] [IsAlgClosed k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (m : Ideal S) [m.IsMaximal]
    (g : S) (hg : g ∉ m) [Algebra.IsStandardSmooth k (Localization.Away g)] :
    Algebra.IsStandardSmoothOfRelativeDimension (Module.finrank k m.Cotangent) k
      (Localization.Away g) := by
  let T := Localization.Away g
  let K := S ⧸ m
  let : Field K := Ideal.Quotient.field m
  have unit : IsUnit (Ideal.Quotient.mk m g) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hg)
  let eval : T →+* K := IsLocalization.Away.lift g unit
  let : Algebra T K := eval.toAlgebra
  have : IsScalarTower S T K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq g unit a).symm
  have : Nontrivial T := eval.domain_nontrivial
  have : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  let diff := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k S T
  let fibre : K ⊗[T] Ω[T⁄k] ≃ₗ[K] K ⊗[S] Ω[S⁄k] :=
    (diff.symm.baseChange T K _ _) ≪≫ₗ AlgebraTensorModule.cancelBaseChange S T K K Ω[S⁄k]
  have deg : Module.finrank k K = 1 := by
    let e := LinearEquiv.ofBijective (Algebra.linearMap k K) (bijective_algebraMap_quotient k m)
    exact e.finrank_eq.symm.trans (Module.finrank_self k)
  have rank : Module.finrank T Ω[T⁄k] = Module.finrank k m.Cotangent := by
    calc
      _ = Module.finrank K (K ⊗[T] Ω[T⁄k]) := by rw [Module.finrank_baseChange]
      _ = Module.finrank K (K ⊗[S] Ω[S⁄k]) := fibre.finrank_eq
      _ = Module.finrank K m.Cotangent := finrank_kaehler_baseChange_eq_finrank_cotangent k S m
      _ = Module.finrank k m.Cotangent := by
        have : IsScalarTower k K m.Cotangent :=
          IsScalarTower.of_algebraMap_smul fun x y => by
            rw [IsScalarTower.algebraMap_apply k S K, IsScalarTower.algebraMap_smul K,
              IsScalarTower.algebraMap_smul S]
        rw [← Module.finrank_mul_finrank k K m.Cotangent, deg, one_mul]
  apply (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth _).mpr
  rw [← Module.finrank_eq_rank]
  rw [rank]

theorem exists_isStandardSmoothOfRelativeDimension_of_formallySmooth
    (k : Type u) (S : Type u) [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (m : Ideal S) [hm : m.IsMaximal] (r : ℕ)
    (hfs : Algebra.FormallySmooth k (Localization.AtPrime m))
    (hr : Module.finrank k m.Cotangent = r) :
    ∃ g ∉ m, Algebra.IsStandardSmoothOfRelativeDimension r k (Localization.Away g) := by
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt k m := hfs
  obtain ⟨a, ha, smooth⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k m
  exact ⟨a, ha, hr ▸ chartDimension k m a ha⟩

end SmoothOfClosedPoints

namespace AlgebraicGeometry

theorem SmoothOfRelativeDimension.of_forall_isClosed
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [CompactSpace X]
    (f : X ⟶ Spec (.of k)) (r : ℕ)
    (h : ∀ z : X, IsClosed ({z} : Set X) →
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.FiniteType k S)
        (ι : Spec (.of S) ⟶ X) (_ : IsOpenImmersion ι)
        (_ : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k S)))
        (p : PrimeSpectrum S), ι p = z ∧
          Algebra.FormallySmooth k (Localization.AtPrime p.asIdeal) ∧
          Module.finrank k p.asIdeal.Cotangent = r) :
    SmoothOfRelativeDimension r f := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} r) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} r)
  let Z := {z : X // IsClosed ({z} : Set X)}
  have chart (z : Z) : ∃ V : X.Opens, z.val ∈ V ∧ SmoothOfRelativeDimension r (V.ι ≫ f) := by
    obtain ⟨S, _, _, _, i, _, base, p, point, smooth, rank⟩ := h z.val z.property
    have closed : IsClosed ({p} : Set (PrimeSpectrum S)) := by
      have pre : i ⁻¹' {z.val} = ({p} : Set (PrimeSpectrum S)) :=
        Set.ext fun t => show i t = z.val ↔ t = p from
          ⟨fun e => i.isOpenEmbedding.injective (e.trans point.symm),
            fun e => (congrArg i e).trans point⟩
      exact pre ▸ z.property.preimage i.continuous
    have : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp closed
    obtain ⟨g, hg, dim⟩ :=
      SmoothOfClosedPoints.exists_isStandardSmoothOfRelativeDimension_of_formallySmooth
        k S p.asIdeal r smooth rank
    let T := Localization.Away g
    let j := Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫ i
    have : IsOpenImmersion j := by dsimp only [j, T]; infer_instance
    have hd : SmoothOfRelativeDimension r (j ≫ f) := by
      dsimp only [j]
      rw [Category.assoc, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq,
        HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap r).mpr dim)
    refine ⟨j.opensRange, ?_, ?_⟩
    · have mem : p ∈ Set.range (PrimeSpectrum.comap (algebraMap S T)) := by
        rw [PrimeSpectrum.localization_away_comap_range T g]
        exact hg
      obtain ⟨q, eq⟩ := mem
      exact ⟨q, (congrArg i eq).trans point⟩
    · rw [← j.isoOpensRange_inv_comp, Category.assoc]
      exact IsZariskiLocalAtSource.comp hd _
  choose V mem smooth using chart
  refine IsZariskiLocalAtSource.of_iSup_eq_top V ?_ smooth
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨z, hz, closed⟩ := (isClosed_closure (s := ({x} : Set X))).exists_closed_singleton
    ⟨x, subset_closure rfl⟩
  have spec : x ⤳ z := specializes_iff_mem_closure.mpr hz
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨z, closed⟩, spec.mem_open (V ⟨z, closed⟩).isOpen (mem ⟨z, closed⟩)⟩

end AlgebraicGeometry
