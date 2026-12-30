/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.Sober
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.SchemeTheory.RingTheory.Smooth.DifferentialCriteria
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.Transcendence
import StacksFrontier.Topology.Sober.Generization

/-! # Dense fiberwise extension loci near maximal points of the special fiber -/

@[expose] public section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TensorProduct Filter

universe u

namespace DenseSliceLocus

/-- The component containing a point supplies a maximal generization. -/
theorem exists_maximal_specializes {α : Type*} [TopologicalSpace α] [QuasiSober α] [T0Space α]
    (q : α) : ∃ θ : α, θ ⤳ q ∧ ∀ y : α, y ⤳ θ → y = θ := by
  obtain ⟨x, hx⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := q))
    isClosed_irreducibleComponent
  refine ⟨x, hx.specializes mem_irreducibleComponent,
    TopologicalSpace.forall_specializes_eq_of_mem_genericPoints ?_⟩
  change closure {x} ∈ irreducibleComponents α
  rw [hx.def]
  exact irreducibleComponent_mem_irreducibleComponents q

theorem exists_fibre_maximal {P Y : Scheme.{u}} (g : P ⟶ Y) (q : P) :
    ∃ θ : P, g.base θ = g.base q ∧ θ ⤳ q ∧ ∀ y : P, g.base y = g.base q → y ⤳ θ → y = θ := by
  let S := {y : P | g.base y = g.base q}
  have : QuasiSober S := (g.fiberHomeo (g.base q)).symm.isOpenEmbedding.quasiSober
  obtain ⟨x, gen, maximal⟩ := exists_maximal_specializes (⟨q, rfl⟩ : S)
  refine ⟨x.val, x.property, gen.map continuous_subtypeVal, fun y hy sp => ?_⟩
  have ind : IsInducing (Subtype.val : S → P) := ⟨rfl⟩
  exact congrArg Subtype.val (maximal ⟨y, hy⟩ (ind.specializes_iff.mp sp))

private def TopAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∀ y : X, f.base y = f.base x → y ⤳ x → y = x

/-- The generic points in a fibre can be read in any open affine chart,
even if the target chart is only injective. -/
private theorem topSpec {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (u : Spec (.of A) ⟶ Y) [IsOpenImmersion u]
    (v : Spec (.of B) ⟶ X) [IsOpenImmersion v]
    (comm : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ u)
    (p : PrimeSpectrum B) :
    TopAt f (v p) ↔ p.asIdeal ∈ ((p.asIdeal.under A).map (algebraMap A B)).minimalPrimes := by
  have same (q : PrimeSpectrum B) :
      f.base (v q) = f.base (v p) ↔ q.asIdeal.under A = p.asIdeal.under A := by
    change (v ≫ f) q = (v ≫ f) p ↔ _
    erw [comm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      u.isOpenEmbedding.injective.eq_iff]
    exact ⟨fun e => congrArg PrimeSpectrum.asIdeal e, fun e => PrimeSpectrum.ext e⟩
  constructor
  · intro top
    refine ⟨⟨p.isPrime, Ideal.map_le_iff_le_comap.mpr le_rfl⟩, ?_⟩
    rintro I ⟨prime, contains⟩ sub
    let q : PrimeSpectrum B := ⟨I, prime⟩
    have eq := top (v q) ((same q).mpr (le_antisymm (Ideal.comap_mono sub)
      (Ideal.map_le_iff_le_comap.mp contains)))
      (((PrimeSpectrum.le_iff_specializes q p).mp sub).map v.continuous)
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal (v.isOpenEmbedding.injective eq)).symm
  · intro minimal y he sp
    obtain ⟨q, rfl⟩ := sp.mem_open v.isOpenEmbedding.isOpen_range ⟨p, rfl⟩
    have le := (PrimeSpectrum.le_iff_specializes q p).mpr
      (v.isOpenEmbedding.isInducing.specializes_iff.mp sp)
    have ge := minimal.2 ⟨q.isPrime, Ideal.map_le_iff_le_comap.mpr
      (le_of_eq ((same q).mp he).symm)⟩ le
    exact congrArg v.base (PrimeSpectrum.ext (le_antisymm le ge))

section Charts

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R))

/-- On a tensor chart, a maximal point in the fibre has the full transcendence
degree of its second component. This degree cannot increase under specialization
after shrinking the first chart. -/
private theorem spread {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra.FiniteType R B]
    (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hv : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (i : Spec (.of (A ⊗[R] B)) ⟶ pullback f f) [IsOpenImmersion i]
    (hi : i ≫ pullback.fst f f = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B))) ≫ u)
    (hj : i ≫ pullback.snd f f = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) ≫ v)
    (c : PrimeSpectrum (A ⊗[R] B))
    (special : (pullback.fst f f ≫ f).base (i c) = IsLocalRing.closedPoint R) :
    ∀ᶠ a in 𝓝 ((pullback.fst f f).base (i c)), ∀ q : PrimeSpectrum (A ⊗[R] B),
      c ⤳ q → (pullback.fst f f).base (i q) = a →
      TopAt (pullback.fst f f) (i q) → TopAt (pullback.fst f f) (i c) := by
  let right := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom
  let π := Spec.map (CommRingCat.ofHom right)
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] B)))
  have first (q : PrimeSpectrum (A ⊗[R] B)) : (pullback.fst f f).base (i q) = u (ρ q) :=
    congrArg (fun m : Spec (.of (A ⊗[R] B)) ⟶ X => m q) hi
  have second (q : PrimeSpectrum (A ⊗[R] B)) : (pullback.snd f f).base (i q) = v (π q) :=
    congrArg (fun m : Spec (.of (A ⊗[R] B)) ⟶ X => m q) hj
  have base (q : PrimeSpectrum (A ⊗[R] B)) :
      q.asIdeal.under R = (π q).asIdeal.under R := by
    rw [← Ideal.under_under (B := A)]
    have eq : (u ≫ f) (ρ q) = (v ≫ f) (π q) := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← first, ← second]
      exact congrArg (fun k : pullback f f ⟶ Spec (.of R) => k (i q)) pullback.condition
    rw [hu, hv] at eq
    exact congrArg PrimeSpectrum.asIdeal eq
  have : c.asIdeal.IsPrime := c.isPrime
  obtain ⟨s, away, bound⟩ :=
    Algebra.FiniteType.exists_notMem_under_forall_trdeg_quotient_le (A := A) c.asIdeal
  have near : (pullback.fst f f).base (i c) ∈ u ''ᵁ (PrimeSpectrum.basicOpen s) :=
    ⟨ρ c, away, (first c).symm⟩
  filter_upwards [(u ''ᵁ (PrimeSpectrum.basicOpen s)).is_open'.mem_nhds near] with a ha
  rintro q sp rfl top
  have : q.asIdeal.IsPrime := q.isPrime
  have le := (PrimeSpectrum.le_iff_specializes c q).mpr sp
  have closed : (pullback.fst f f ≫ f).base (i q) = IsLocalRing.closedPoint R := by
    have gen := (sp.map i.continuous).map (pullback.fst f f ≫ f).continuous
    rw [special] at gen
    exact (closure_minimal (Set.Subset.rfl) (IsLocalRing.isClosed_singleton_closedPoint R)
      gen.mem_closure : _ ∈ ({IsLocalRing.closedPoint R} : Set (Spec (.of R))))
  have topRight : TopAt f (v (π q)) := by
    rw [← second]
    intro y eq gen
    have sy : f.base y = IsLocalRing.closedPoint R := by
      rw [eq, ← Scheme.Hom.comp_apply, ← pullback.condition]
      exact closed
    obtain ⟨w, hw, fst, snd⟩ := exists_specializes_fst_eq_snd_eq_of_specializes_snd
      f (i q) closed y gen sy
    exact snd.symm.trans (congrArg (pullback.snd f f).base (top w fst hw))
  have eq : π c = π q := by
    apply v.isOpenEmbedding.injective
    apply topRight
    · rw [← second, ← second]
      change (pullback.snd f f ≫ f) (i c) = (pullback.snd f f ≫ f) (i q)
      rw [← pullback.condition]
      exact special.trans closed.symm
    · exact (sp.map π.continuous).map v.continuous
  have minimal := (topSpec f (𝟙 _) v (by rw [Category.comp_id, hv]) (π q)).mp topRight
  have degree (x : PrimeSpectrum (A ⊗[R] B)) (same : π x = π q) :=
    have : x.asIdeal.IsPrime := x.isPrime
    Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
      (R := R) (A := A) (A' := B) x.asIdeal (by
        rw [base]
        change (π x).asIdeal ∈ (((π x).asIdeal.under R).map (algebraMap R B)).minimalPrimes
        rw [same]
        exact minimal)
  have atQ := (degree q rfl).2.mp ((topSpec _ u i hi q).mp top)
  apply (topSpec _ u i hi c).mpr
  apply (degree c eq).2.mpr
  apply le_antisymm (degree c eq).1
  let dim := fun t : PrimeSpectrum B => Algebra.trdeg (R ⧸ t.asIdeal.under R) (B ⧸ t.asIdeal)
  refine (congrArg dim eq).le.trans (atQ.ge.trans (bound q.asIdeal le ?_))
  obtain ⟨b, hb, he⟩ := ha
  have equal : b = ρ q := u.isOpenEmbedding.injective (he.trans (first q))
  subst b
  exact hb


/-- Apply the affine estimate in a given rectangle. When it misses c, it
misses all specializations of c, so no shrinking is needed there. -/
private theorem rectangle [LocallyOfFiniteType f] (U V : X.Opens)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (c : ↑(pullback f f)) (special : (pullback.fst f f ≫ f).base c = IsLocalRing.closedPoint R) :
    ∀ᶠ a in 𝓝 ((pullback.fst f f).base c), ∀ y : ↑(pullback f f),
      c ⤳ y → (pullback.fst f f).base y = a → a ∈ U → (pullback.snd f f).base y ∈ V →
      TopAt (pullback.fst f f) y → TopAt (pullback.fst f f) c := by
  let u := hu.fromSpec
  let v := hv.fromSpec
  have : IsOpenImmersion u := hu.isOpenImmersion_fromSpec
  have : IsOpenImmersion v := hv.isOpenImmersion_fromSpec
  let : Algebra R Γ(X, U) := (Spec.preimage (u ≫ f)).hom.toAlgebra
  let : Algebra R Γ(X, V) := (Spec.preimage (v ≫ f)).hom.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))
  let h := Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V)))
  have left : u ≫ f = g := (Spec.map_preimage (u ≫ f)).symm
  have right : v ≫ f = h := (Spec.map_preimage (v ≫ f)).symm
  have : Algebra.FiniteType R Γ(X, V) := by
    have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V)))) :=
      show LocallyOfFiniteType h from right ▸ (inferInstance : LocallyOfFiniteType (v ≫ f))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at ft
    exact RingHom.finiteType_algebraMap.mp ft
  let m := pullback.map g h f f u v (𝟙 _) ((Category.comp_id _).trans left.symm)
    ((Category.comp_id _).trans right.symm)
  have : IsOpenImmersion m := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion u) (inferInstance : IsOpenImmersion v) left.symm right.symm
  let e := pullbackSpecIso R Γ(X, U) Γ(X, V)
  let i := e.inv ≫ m
  have inside (y : ↑(pullback f f)) (a : (pullback.fst f f).base y ∈ U)
      (b : (pullback.snd f f).base y ∈ V) : y ∈ Set.range i.base := by
    have mem : y ∈ Set.range m.base := by
      unfold m
      rw [Scheme.Pullback.range_map]
      exact ⟨by change _ ∈ Set.range hu.fromSpec.base; rwa [IsAffineOpen.range_fromSpec],
        by change _ ∈ Set.range hv.fromSpec.base; rwa [IsAffineOpen.range_fromSpec]⟩
    obtain ⟨x, rfl⟩ := mem
    obtain ⟨w, eq⟩ := (Scheme.homeoOfIso e.symm).surjective x
    exact ⟨w, congrArg m.base eq⟩
  by_cases mem : c ∈ Set.range i.base
  · obtain ⟨p, rfl⟩ := mem
    have estimate := spread (A := Γ(X, U)) (B := Γ(X, V)) f u v left right i
      (by simp only [i, e, m, pullback.map, Category.assoc, pullback.lift_fst]
          rw [pullbackSpecIso_inv_fst'_assoc])
      (by simp only [i, e, m, pullback.map, Category.assoc, pullback.lift_snd]
          rw [pullbackSpecIso_inv_snd_assoc]
          rfl) p special
    filter_upwards [estimate] with a ha
    rintro y sp rfl hU hV top
    obtain ⟨q, rfl⟩ := inside y hU hV
    exact ha q (i.isOpenEmbedding.isInducing.specializes_iff.mp sp) rfl top
  · refine Eventually.of_forall ?_
    rintro _ y sp rfl hU hV _
    exact (mem (sp.mem_open i.isOpenEmbedding.isOpen_range (inside y hU hV))).elim

end Charts

end DenseSliceLocus

open DenseSliceLocus in
theorem exists_mem_opens_forall_dense_preimage_fst_of_forall_maximal_mem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (Z : (pullback f f).Opens)
    (hZ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Z)
    (ξ : X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ) :
    ∃ N : X.Opens, ξ ∈ N ∧ ∀ a : X, a ∈ N → f.base a = IsLocalRing.closedPoint R →
      Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = a} → ↑(pullback
        f f)) ⁻¹'
        (Z : Set ↑(pullback f f))) :=
  by
    classical
    let p := pullback.fst f f
    let q := pullback.snd f f
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    have : IsLocallyNoetherian (pullback f f) := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
    have : CompactSpace ↑(pullback f f) := QuasiCompact.compactSpace_of_compactSpace (p ≫ f)
    have : IsNoetherian (pullback f f) := {}
    let C := {x : ↑(pullback f f) | (p ≫ f).base x = IsLocalRing.closedPoint R} \ (Z : Set _)
    have closed : IsClosed C :=
      ((IsLocalRing.isClosed_singleton_closedPoint R).preimage (p ≫ f).continuous).sdiff Z.is_open'
    have : QuasiSober C := closed.isClosedEmbedding_subtypeVal.quasiSober
    have : TopologicalSpace.NoetherianSpace C := TopologicalSpace.NoetherianSpace.set C
    have finite : (genericPoints C).Finite :=
      genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have : Finite (genericPoints C) := finite.to_subtype
    let F := X.affineCover.finiteSubcover
    let U (i : F.I₀) := (F.f i).opensRange
    have aff (i : F.I₀) : IsAffineOpen (U i) := isAffineOpen_opensRange (F.f i)
    have avoid (b : genericPoints C) : ∀ᶠ a in 𝓝 ξ, ∀ y : ↑(pullback f f),
        b.val.val ⤳ y → p.base y = a → TopAt p y → False := by
      let c := b.val.val
      have special : (p ≫ f).base c = IsLocalRing.closedPoint R := b.val.property.1
      by_cases eq : p.base c = ξ
      · have all (i j : F.I₀) := rectangle f (U i) (U j) (aff i) (aff j) c special
        rw [← eq]
        filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (all i))] with a estimate
        intro y gen base top
        have atC : TopAt p c := estimate (F.idx a) (F.idx (q.base y)) y gen base
          (F.covers a) (F.covers _) top
        apply b.val.property.2
        apply hZ c ((congrArg f.base eq).trans hξ)
        intro w sp sw
        refine atC w ?_ sp
        rw [eq]
        exact hξmax _ (eq ▸ sp.map p.continuous) sw
      · have out : ξ ∉ closure {p.base c} :=
          fun h => eq (hξmax _ (specializes_iff_mem_closure.mpr h) special)
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds out] with a outside
        rintro y gen rfl _
        exact outside (gen.map p.continuous).mem_closure
    obtain ⟨N, sub, op, member⟩ := mem_nhds_iff.mp (eventually_all.mpr avoid)
    refine ⟨⟨N, op⟩, member, ?_⟩
    intro a ha special
    apply (Subtype.dense_iff (s := {q : ↑(pullback f f) | p.base q = a})).mpr
    rintro y (hy : p.base y = a)
    obtain ⟨x, hx, sp, top⟩ := exists_fibre_maximal p y
    have good : x ∈ Z := by
      by_contra bad
      have xc : x ∈ C := ⟨by change f.base (p.base x) = _; rw [hx, hy, special], bad⟩
      obtain ⟨c, gen, maximal⟩ := exists_maximal_specializes (⟨x, xc⟩ : C)
      apply sub ha ⟨c, TopologicalSpace.mem_genericPoints_of_forall_specializes_eq maximal⟩ x
        (gen.map continuous_subtypeVal) (hx.trans hy)
      exact fun z h => top z (h.trans hx)
    refine closure_mono ?_ sp.mem_closure
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨⟨x, hx.trans hy⟩, good, rfl⟩

end NeronModelInfra
