/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import StacksFrontier.AlgebraicGeometry.Scheme.SectionsAlgebraOverBase
public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.NoetherianSpace
public import Nyll.SchemeTheory.Morphisms.ProperBirationalSeparated
public import Nyll.SchemeTheory.Fibers.ClosedPointConnected
public import Nyll.SchemeTheory.Morphisms.ProperGlobalSectionsFinite
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.AdicCompletionLocalRing
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.ImmersionClosedness
import Nyll.SchemeTheory.Morphisms.ProperHenselianClopenLift
import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
import Nyll.SchemeTheory.RingTheory.AdicCompletion.FiniteModules
import StacksFrontier.RingTheory.Henselian.Criteria

/-!
# Properness over local bases

Valuative bounds on sections, lifting clopen components over complete local rings, and
properness detected by a geometrically connected closed fiber with a section.
-/

@[expose] public section

section Diagonal

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Universal closedness characterizes closed immersions among diagonals. -/
theorem IsSeparated.eq_diagonal_universallyClosed :
    @IsSeparated = MorphismProperty.diagonal (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
  funext fun _ => funext fun _ => funext fun f => propext <|
    (isSeparated_iff f).trans (isClosedImmersion_iff_universallyClosed (pullback.diagonal f))

theorem IsSeparated.iff_universallyClosed_diagonal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsSeparated f ↔ UniversallyClosed (pullback.diagonal f) := by
  rw [IsSeparated.eq_diagonal_universallyClosed]
  exact Iff.rfl

end AlgebraicGeometry
end Diagonal

section

namespace SchemeTheory.Properness.ValuativeBounds
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.ProperBounded

variable {X : Scheme.{u}} {L : Type u} [CommRing L]

/-- Sections evaluated in the coordinate ring of an affine test scheme. -/
def evalHom (a : Spec (.of L) ⟶ X) (V : X.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) : Γ(X, V) →+* L :=
  (a.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of L)).hom).hom

theorem ofHom_evalHom (a : Spec (.of L) ⟶ X) (V : X.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    CommRingCat.ofHom (evalHom a V h) = a.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of L)).hom :=
  rfl

theorem evalHom_apply (a : Spec (.of L) ⟶ X) (V : X.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) (g : Γ(X, V)) :
    evalHom a V h g = (Scheme.ΓSpecIso (.of L)).hom (a.appLE V ⊤ h g) :=
  rfl

theorem top_le_preimage_of_mem [IsLocalRing L] (a : Spec (.of L) ⟶ X) {V : X.Opens}
    (h : a.base (IsLocalRing.closedPoint L) ∈ V) : ⊤ ≤ a ⁻¹ᵁ V :=
  fun x _ => (IsLocalRing.specializes_closedPoint x).mem_open (a ⁻¹ᵁ V).isOpen h

theorem eq_specMap_evalHom_comp_fromSpec (a : Spec (.of L) ⟶ X)
    {V : X.Opens} (hV : IsAffineOpen V) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    a = Spec.map (CommRingCat.ofHom (evalHom a V h)) ≫ hV.fromSpec := by
  rw [ofHom_evalHom, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec a hV (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc,
    Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

theorem fromSpec_comp_eq {V : X.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec ≫ f = Spec.map (f.sectionsRingMap V) := by
  unfold Scheme.Hom.sectionsRingMap
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV
    (f.opens_le_preimage_top V)).symm

theorem evalHom_comp_algK (φ : K →+* L) (a : Spec (.of L) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom φ)) (V : X.Opens) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    (evalHom a V h).comp (f.sectionsRingMap V).hom = φ := by
  change (f.sectionsRingMap V ≫ a.appLE _ _ h ≫ (Scheme.ΓSpecIso (.of L)).hom).hom = φ
  rw [← Category.assoc, Scheme.Hom.sectionsRingMap_comp, ha, Scheme.Hom.sectionsRingMap,
    Scheme.Hom.appLE_top_eq_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  rfl

/-- A divisibility-monotone bound can be made uniform over a compact parameter space. -/
private theorem patch {R J T : Type u} [CommRing R] [IsDomain R] [TopologicalSpace T]
    [CompactSpace T] (z : J → T) (P : R → J → Prop)
    (mono : ∀ {c d j}, c ∣ d → P c j → P d j)
    (localBound : ∀ t : T, ∃ (D : TopologicalSpace.Opens T) (c : R),
      t ∈ D ∧ c ≠ 0 ∧ ∀ j, z j ∈ D → P c j) :
    ∃ c : R, c ≠ 0 ∧ ∀ j, P c j := by
  classical
  choose D c ht hc hp using localBound
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun t => (D t : Set T))
    (fun t => (D t).isOpen) (fun t _ => Set.mem_iUnion.mpr ⟨t, ht t⟩)
  refine ⟨∏ t ∈ F, c t, Finset.prod_ne_zero_iff.mpr (fun t _ => hc t), fun j => ?_⟩
  obtain ⟨t, h, hj⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (z j)))
  exact mono (Finset.dvd_prod_of_mem c h) (hp t j hj)

section Coordinates
variable {J : Type u} {E : J → Type u} [∀ j, Field (E j)]

/-- Every prime quotient of a product of fields is a field. -/
private theorem fieldAt (q : PrimeSpectrum (∀ j, E j)) :
    IsField ((∀ j, E j) ⧸ q.asIdeal) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    let t : ∀ j, E j := fun j => (b j)⁻¹
    have ht : b * t * b = b := by
      funext j
      change b j * (b j)⁻¹ * b j = b j
      by_cases h : b j = 0
      · rw [h, zero_mul, zero_mul]
      · rw [mul_inv_cancel₀ h, one_mul]
    refine ⟨Ideal.Quotient.mk q.asIdeal t, mul_right_cancel₀ hx ?_⟩
    rw [← map_mul, ← map_mul, ht, one_mul]

/-- An equation in a prime quotient holds on all coordinates of a principal
neighborhood. The multiplier is the characteristic function of its equalizer. -/
private theorem mask {F : Type u} [Field F] (π : (∀ j, E j) →+* F)
    {b d : ∀ j, E j} (eq : π b = π d) :
    ∃ t : ∀ j, E j, π t ≠ 0 ∧ ∀ j, t j ≠ 0 → b j = d j := by
  classical
  let w : ∀ j, E j := fun j => (b j - d j)⁻¹
  refine ⟨1 - (b - d) * w, ?_, fun j hj => Classical.byContradiction fun h => hj ?_⟩
  · rw [map_sub, map_one, map_mul, map_sub, eq, sub_self, zero_mul, sub_zero]
    exact one_ne_zero
  · change 1 - (b j - d j) * (b j - d j)⁻¹ = 0
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr h), sub_self]

variable {R : Type u} [CommRing R] [IsDomain R] {F : Type u} [Field F]
  (π : (∀ j, E j) →+* F) (V : ∀ j, ValuationSubring (E j)) (r : R →+* (∀ j, E j))

/-- In a field quotient, a uniformly bounded family up to a scalar denominator
defines an element of the valuation ring used to test properness. -/
private def boundedRing (onto : Function.Surjective π) (integral : ∀ c j, r c j ∈ V j) :
    ValuationSubring F where
  carrier := {x | ∃ c : R, c ≠ 0 ∧ ∃ b : ∀ j, E j,
    (∀ j, b j ∈ V j) ∧ π b = π (r c) * x}
  one_mem' := ⟨1, one_ne_zero, r 1, integral 1, (mul_one _).symm⟩
  zero_mem' := ⟨1, one_ne_zero, 0, fun j => (V j).zero_mem, by rw [map_zero, mul_zero]⟩
  neg_mem' := by
    rintro x ⟨c, hc, b, hb, h⟩
    exact ⟨c, hc, -b, fun j => neg_mem (hb j), by rw [map_neg, h, mul_neg]⟩
  mul_mem' := by
    rintro x y ⟨c, hc, b, hb, h⟩ ⟨e, he, d, hd, k⟩
    refine ⟨c * e, mul_ne_zero hc he, b * d, fun j => mul_mem (hb j) (hd j), ?_⟩
    rw [map_mul, h, k, map_mul, map_mul, mul_mul_mul_comm (π (r c)) x]
  add_mem' := by
    rintro x y ⟨c, hc, b, hb, h⟩ ⟨e, he, d, hd, k⟩
    refine ⟨c * e, mul_ne_zero hc he, r e * b + r c * d,
      fun j => add_mem (mul_mem (integral e j) (hb j))
        (mul_mem (integral c j) (hd j)), ?_⟩
    rw [map_add, map_mul, map_mul, h, k, map_mul, map_mul, mul_add,
      mul_left_comm (π (r e)) (π (r c)), mul_assoc, mul_assoc]
  mem_or_inv_mem' x := by
    classical
    obtain ⟨a, rfl⟩ := onto x
    let b : ∀ j, E j := fun j => if a j ∈ V j then a j else (a j)⁻¹
    have hb : ∀ j, b j ∈ V j := by
      intro j
      unfold b
      split
      · assumption
      · exact ((V j).mem_or_inv_mem _).resolve_left ‹_›
    have factor : (a - b) * (a * b - 1) = 0 := by
      funext j
      change (a j - b j) * (a j * b j - 1) = 0
      unfold b
      split
      · rw [sub_self, zero_mul]
      · have ne : a j ≠ 0 := fun h => ‹a j ∉ V j› (h.symm ▸ (V j).zero_mem)
        rw [mul_inv_cancel₀ ne, sub_self, mul_zero]
    have h := congrArg π factor
    rw [map_mul, map_sub, map_sub, map_mul, map_one, map_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at h
    rcases h with h | h
    · exact Or.inl ⟨1, one_ne_zero, b, hb, by rw [map_one, map_one, one_mul, h]⟩
    · exact Or.inr ⟨1, one_ne_zero, b, hb, by
        rw [map_one, map_one, one_mul, inv_eq_of_mul_eq_one_right h]⟩

end Coordinates

section Chart
variable {W D : X.Opens} {F : Type u} [Field F]

private theorem nonvanishing (a : Spec (.of F) ⟶ X) (hW : IsAffineOpen W)
    (h : ⊤ ≤ a ⁻¹ᵁ W) (e : Γ(X, W)) :
    (⊤ ≤ a ⁻¹ᵁ X.basicOpen e) ↔ evalHom a W h e ≠ 0 := by
  have mem : ∀ x : PrimeSpectrum F,
      a x ∈ X.basicOpen e ↔ evalHom a W h e ∉ x.asIdeal := by
    intro x
    conv_lhs => erw [eq_specMap_evalHom_comp_fromSpec a hW h, Scheme.Hom.comp_apply]
    change Spec.map (CommRingCat.ofHom (evalHom a W h)) x ∈
      hW.fromSpec ⁻¹ᵁ X.basicOpen e ↔ _
    rw [hW.fromSpec_preimage_basicOpen]
    rfl
  exact ⟨fun k eq => (mem default).mp (k (Set.mem_univ _)) (eq ▸ Ideal.zero_mem _),
    fun ne x _ => (mem x).mpr (by
      let p : PrimeSpectrum F := x
      exact Ideal.notMem_of_isUnit p.asIdeal (isUnit_iff_ne_zero.mpr ne))⟩

private theorem restrict (a : Spec (.of L) ⟶ X) (i : D ≤ W) (h : ⊤ ≤ a ⁻¹ᵁ D)
    (k : ⊤ ≤ a ⁻¹ᵁ W) (b : Γ(X, W)) :
    evalHom a D h (X.presheaf.map (homOfLE i).op b) = evalHom a W k b := by
  have eq : X.presheaf.map (homOfLE i).op ≫ a.appLE D ⊤ h = a.appLE W ⊤ k :=
    a.map_appLE h (homOfLE i).op
  exact congrArg (fun z : Γ(X, W) ⟶ Γ(Spec (.of L), ⊤) => (Scheme.ΓSpecIso (.of L)).hom (z b)) eq

/-- A single equation on a principal open tests a section at every point of the chart. -/
private theorem numerator (hW : IsAffineOpen W) (e : Γ(X, W)) (le : X.basicOpen e ≤ D)
    (g : Γ(X, D)) : ∃ (t : Γ(X, W)) (n : ℕ),
    ∀ {A : Type u} [CommRing A] (a : Spec (.of A) ⟶ X)
      (hw : ⊤ ≤ a ⁻¹ᵁ W) (hd : ⊤ ≤ a ⁻¹ᵁ D) (_ : ⊤ ≤ a ⁻¹ᵁ X.basicOpen e),
      evalHom a D hd g * evalHom a W hw e ^ n = evalHom a W hw t := by
  have := hW.isLocalization_basicOpen e
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, eq⟩ := IsLocalization.surj (Submonoid.powers e)
    (X.presheaf.map (homOfLE le).op g)
  refine ⟨t, n, fun {A} _ a hw hd he => ?_⟩
  rw [← map_pow, ← restrict a le he hd, ← restrict a (X.basicOpen_le e) he hw (e ^ n),
    ← restrict a (X.basicOpen_le e) he hw t,
    ← map_mul]
  exact congrArg (evalHom a _ he) eq

private theorem extend [IsProper f] (S : ValuationSubring F) (φ : K →+* F)
    (hφ : ∀ k, φ k ∈ S) (a : Spec (.of F) ⟶ X) (ha : a ≫ f = Spec.map (CommRingCat.ofHom φ))
    {ι : Type v} (U : ι → X.Opens) (cov : ⨆ i, U i = ⊤) :
    ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∀ g, evalHom a (U i) h g ∈ S := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap S F))
  let p := Spec.map (CommRingCat.ofHom (φ.codRestrict S.toSubring hφ))
  have sq : CommSq a j f p := by
    constructor
    dsimp only [j, p]
    rw [ha, ← Spec.map_comp]
    rfl
  have hp : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f :=
    by rw [← IsProper.eq_valuativeCriterion]; infer_instance
  let test : ValuativeCommSq f := { R := S, K := F, i₁ := a, i₂ := p, commSq := sq }
  obtain ⟨⟨l, eq, -⟩⟩ := (hp.1.1.1.existence test).exists_lift
  change j ≫ l = a at eq
  rw [← eq]
  have mem : l (IsLocalRing.closedPoint S) ∈ (⊤ : X.Opens) := trivial
  rw [← cov, TopologicalSpace.Opens.mem_iSup] at mem
  obtain ⟨i, hi⟩ := mem
  have h := top_le_preimage_of_mem l hi
  refine ⟨i, fun x _ => h (Set.mem_univ (j x)), fun g => ?_⟩
  have pull := Scheme.Hom.appLE_comp_appLE j l (U i) ⊤ ⊤ h (j.opens_le_preimage_top ⊤)
  rw [Scheme.Hom.appLE_top_eq_appTop] at pull
  erw [evalHom_apply, ← pull, ← CommRingCat.comp_apply, Category.assoc]
  dsimp only [j]
  rw [Scheme.ΓSpecIso_naturality]
  exact (evalHom l (U i) h g).property

end Chart

variable (R : Type u) [CommRing R] [IsDomain R] [Algebra R K]

/-- A valued point with its base morphism. -/
private structure Point where
  field : Type u
  [inst : Field field]
  scalar : K →+* field
  ring : ValuationSubring field
  integral : ∀ c : R, scalar (algebraMap R K c) ∈ ring
  map : Spec (.of field) ⟶ X
  hbase : map ≫ f = Spec.map (CommRingCat.ofHom scalar)

attribute [local instance] Point.inst

variable {f R} {ι : Type v} (U : ι → X.Opens) (s : ∀ i, Finset Γ(X, U i))

private def Good (c : R) (p : Point f R) : Prop :=
  ∃ (i : ι) (h : ⊤ ≤ p.map ⁻¹ᵁ U i), ∀ g ∈ s i,
    p.scalar (algebraMap R K c) * evalHom p.map (U i) h g ∈ p.ring

omit [IsDomain R] in
private theorem weaken {p : Point f R} {c d : R} (dvd : c ∣ d) (hc : Good U s c p) :
    Good U s d p := by
  obtain ⟨b, rfl⟩ := dvd
  obtain ⟨i, h, hi⟩ := hc
  refine ⟨i, h, fun g hg => ?_⟩
  rw [map_mul, map_mul, mul_comm _ (p.scalar (algebraMap R K b)), mul_assoc]
  exact mul_mem (p.integral b) (hi g hg)

variable [IsFractionRing R K] [IsProper f]

/-- On a common affine chart, evaluate all sections simultaneously in a product
of fields. At every prime of that product the valuative criterion gives a new
chart and bounds on it. The bounds spread hbase a principal neighborhood. -/
private theorem chartBound (cov : ⨆ i, U i = ⊤) {J : Type u} (p : J → Point f R)
    {W : X.Opens} (hW : IsAffineOpen W) (hw : ∀ j, ⊤ ≤ (p j).map ⁻¹ᵁ W) :
    ∃ c : R, c ≠ 0 ∧ ∀ j, Good U s c (p j) := by
  classical
  let E := fun j => (p j).field
  let B := ∀ j, E j
  let V : ∀ j, ValuationSubring (E j) := fun j => (p j).ring
  let k : K →+* B := RingHom.pi fun j => (p j).scalar
  let r : R →+* B := k.comp (algebraMap R K)
  let b : Γ(X, W) →+* B := RingHom.pi fun j => evalHom (p j).map W (hw j)
  let z : J → PrimeSpectrum B := fun j =>
    ⟨RingHom.ker (Pi.evalRingHom E j), RingHom.ker_isPrime _⟩
  refine patch z (fun c j => Good U s c (p j)) (fun dvd => weaken U s dvd) ?_
  intro q
  let F := B ⧸ q.asIdeal
  let : Field F := (fieldAt q).toField
  let π : B →+* F := Ideal.Quotient.mk q.asIdeal
  let S := boundedRing π V r Ideal.Quotient.mk_surjective (fun c j => (p j).integral c)
  have base : ∀ x, π (k x) ∈ S := by
    intro x
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    refine ⟨d, nonZeroDivisors.ne_zero hd, r a, fun j => (p j).integral a, ?_⟩
    change π (k (algebraMap R K a)) = π (k (algebraMap R K d)) *
      π (k (algebraMap R K a / algebraMap R K d))
    rw [← map_mul, ← map_mul,
      mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)]
  let a := Spec.map (CommRingCat.ofHom (π.comp b)) ≫ hW.fromSpec
  have scalar : b.comp (f.sectionsRingMap W).hom = k := by
    apply RingHom.ext
    intro t
    funext j
    exact DFunLike.congr_fun (evalHom_comp_algK f (p j).scalar (p j).map (p j).hbase W (hw j)) t
  have hbase : a ≫ f = Spec.map (CommRingCat.ofHom (π.comp k)) := by
    dsimp only [a]
    rw [Category.assoc, fromSpec_comp_eq, ← Spec.map_comp, ← scalar]
    rfl
  have ha : ⊤ ≤ a ⁻¹ᵁ W := by
    change ⊤ ≤ Spec.map (CommRingCat.ofHom (π.comp b)) ⁻¹ᵁ (hW.fromSpec ⁻¹ᵁ W)
    rw [hW.fromSpec_preimage_self]
    exact le_top
  have ev : evalHom a W ha = π.comp b := by
    have eq := (eq_specMap_evalHom_comp_fromSpec a hW ha).symm
    unfold a at eq
    rw [cancel_mono, Spec.map_inj] at eq
    exact congrArg CommRingCat.Hom.hom eq
  obtain ⟨i, h, bound⟩ := extend f S (π.comp k) base a hbase U cov
  obtain ⟨e, he, hm⟩ := hW.exists_basicOpen_le
    ⟨a (IsLocalRing.closedPoint F), h (Set.mem_univ _)⟩ (ha (Set.mem_univ _))
  have hd := top_le_preimage_of_mem a hm
  have ne : π (b e) ≠ 0 := by
    change (π.comp b) e ≠ 0
    rw [← ev]
    exact (nonvanishing a hW ha e).mp hd
  have small (j : J) (hj : b e j ≠ 0) : ⊤ ≤ (p j).map ⁻¹ᵁ X.basicOpen e :=
    (nonvanishing (p j).map hW (hw j) e).mpr hj
  have inside (j : J) (hj : b e j ≠ 0) : ⊤ ≤ (p j).map ⁻¹ᵁ U i :=
    (small j hj).trans (Scheme.Hom.preimage_mono _ he)
  have all (A : Finset Γ(X, U i)) :
      ∃ (t : B) (c : R), π t ≠ 0 ∧ c ≠ 0 ∧
        ∀ j, t j ≠ 0 → ∃ hj : b e j ≠ 0, ∀ g ∈ A,
          r c j * evalHom (p j).map (U i) (inside j hj) g ∈ V j := by
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨b e, 1, ne, one_ne_zero, fun _ hj => ⟨hj, fun _ hg => (Finset.notMem_empty _ hg).elim⟩⟩
    | @insert g A _ ih =>
      obtain ⟨t, d, ht, hd', old⟩ := ih
      obtain ⟨c, hc, y, hy, eq⟩ := bound g
      obtain ⟨m, n, num⟩ := numerator hW e he g
      have hn := num a ha h hd
      rw [ev, RingHom.comp_apply, RingHom.comp_apply] at hn
      have agree : π (y * b e ^ n) = π (r c * b m) := by
        rw [map_mul, map_pow, eq, mul_assoc, hn, map_mul]
      obtain ⟨w, hw', maskEq⟩ := mask π agree
      refine ⟨t * w, c * d, by rw [map_mul]; exact mul_ne_zero ht hw',
        mul_ne_zero hc hd', fun j hj => ?_⟩
      obtain ⟨htj, hwj⟩ := mul_ne_zero_iff.mp (show t j * w j ≠ 0 from hj)
      obtain ⟨hej, hA⟩ := old j htj
      refine ⟨hej, fun x hx => ?_⟩
      rw [map_mul, Pi.mul_apply]
      rcases Finset.mem_insert.mp hx with hnew | hx
      · subst g
        have eqj : r c j * evalHom (p j).map (U i) (inside j hej) x = y j := by
          apply mul_right_cancel₀ (pow_ne_zero n hej)
          rw [mul_assoc, show b e j = evalHom (p j).map W (hw j) e from rfl,
            num _ (hw j) (inside j hej) (small j hej)]
          exact (maskEq j hwj).symm
        rw [mul_comm (r c j), mul_assoc, eqj]
        exact mul_mem ((p j).integral d) (hy j)
      · rw [mul_assoc]
        exact mul_mem ((p j).integral c) (hA x hx)
  obtain ⟨t, c, ht, hc, good⟩ := all (s i)
  refine ⟨PrimeSpectrum.basicOpen t, c, (PrimeSpectrum.mem_basicOpen t q).mpr
    (fun hq => ht (Ideal.Quotient.eq_zero_iff_mem.mpr hq)), hc, fun j hj => ?_⟩
  obtain ⟨hj', hgood⟩ := good j ((PrimeSpectrum.mem_basicOpen t (z j)).mp hj)
  exact ⟨i, inside j hj', hgood⟩

private theorem uniform (cov : ⨆ i, U i = ⊤) :
    ∃ c : R, c ≠ 0 ∧ ∀ p : Point f R, Good U s c p := by
  classical
  by_contra bad
  have fail (d : {c : R // c ≠ 0}) : ∃ p : Point f R, ¬ Good U s d.val p :=
    not_forall.mp fun h => bad ⟨d.val, d.property, h⟩
  choose p hp using fail
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let z := fun d => (p d).map (IsLocalRing.closedPoint (p d).field)
  have localBound (x : X) : ∃ (D : X.Opens) (c : R), x ∈ D ∧ c ≠ 0 ∧
      ∀ j, z j ∈ D → Good U s c (p j) := by
    obtain ⟨D, hD, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
    obtain ⟨c, hc, good⟩ := chartBound U s cov (fun j : {j // z j ∈ D} => p j.val) hD
      (fun j => top_le_preimage_of_mem _ j.property)
    exact ⟨D, c, hx, hc, fun j hj => good ⟨j, hj⟩⟩
  obtain ⟨c, hc, good⟩ :=
    patch z (fun c j => Good U s c (p j)) (fun dvd => weaken U s dvd) localBound
  exact hp ⟨c, hc⟩ (good ⟨c, hc⟩)

end AlgebraicGeometry.ProperBounded

open AlgebraicGeometry.ProperBounded in
theorem
    _root_.AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    {ι : Type v} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤) (s : ∀ i, Finset Γ(X, U i)) :
    ∃ c : R, c ≠ 0 ∧
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R V]
        (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L] [Algebra R L] [IsScalarTower R V
          L]
        [Algebra K L] [IsScalarTower R K L]
        (a : Spec (CommRingCat.of L) ⟶ X), a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃ (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i), ∀ g ∈ s i,
          algebraMap R L c * (Scheme.ΓSpecIso (CommRingCat.of L)).hom (a.appLE (U i) ⊤ h g) ∈
            Set.range (algebraMap V L) := by
  obtain ⟨c, hc, good⟩ := uniform (R := R) (f := f) U s hcov
  refine ⟨c, hc, ?_⟩
  intro A _ _ _ _ F _ _ _ _ _ _ _ a ha
  let p : Point f R :=
    { field := F
      scalar := algebraMap K F
      ring := (ValuationRing.valuation A F).valuationSubring
      integral := fun r => (ValuationRing.mem_integer_iff A F _).mpr
        ⟨algebraMap R A r, (IsScalarTower.algebraMap_apply R A F r).symm.trans
          (IsScalarTower.algebraMap_apply R K F r)⟩
      map := a
      hbase := ha }
  obtain ⟨i, hi, bound⟩ := good p
  refine ⟨i, hi, fun g hg => ?_⟩
  rw [IsScalarTower.algebraMap_apply R K F]
  exact (ValuationRing.mem_integer_iff A F _).mp (bound g hg)

end

end SchemeTheory.Properness.ValuativeBounds
end

namespace AlgebraicGeometry

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

/-- A complete local ring is Henselian, so the closed fibre detects clopens. -/
theorem exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι]
    (V₀ : Set ↥(pullback q ι)) (hV₀ : IsClopen V₀) :
    ∃ V : Set P, IsClopen V ∧ pullback.fst q ι ⁻¹' V = V₀ := by
  have : HenselianLocalRing A := henselianLocalRing_of_isAdicComplete_maximalIdeal A
  exact exists_isClopen_preimage_of_isProper_of_henselianLocalRing q ι V₀ hV₀

private theorem clopen_inside_open_of_closed_fibre
    {R : Type u} [CommRing R] [IsLocalRing R] {P : Scheme.{u}} (q : P ⟶ Spec (.of R))
    [IsProper q] {V W : Set P} (hV : IsClosed V) (hW : IsOpen W)
    (h : ∀ x, q x = closedPoint R → x ∈ V → x ∈ W) : V ⊆ W := by
  intro x hx
  by_contra hn
  have hc := q.isClosedMap _ (hV.inter hW.isClosed_compl)
  obtain ⟨z, ⟨hz, hz'⟩, he⟩ :=
    (specializes_closedPoint (q x)).mem_closed hc ⟨x, ⟨hx, hn⟩, rfl⟩
  exact hz' (h z he hz)

/-- A proper closed fibre cuts out a clopen neighbourhood inside a Nagata compactification. -/
theorem exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι] [IsProper (pullback.snd f ι)] :
    ∃ U : X.Opens, IsClosed (U : Set X) ∧ IsProper (U.ι ≫ f) ∧
      Set.range (pullback.fst f ι) ⊆ (U : Set X) := by
  obtain ⟨c, _⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let j := c.immersion
  let q := c.toBase
  let p := pullback.fst q ι
  let i := pullback.snd j p
  have hbase : j ≫ q = f := c.immersion_toBase
  have hp : IsProper (pullback.snd (j ≫ q) ι) := by rw [hbase]; infer_instance
  have : IsProper (i ≫ pullback.snd q ι) := by
    dsimp only [i, p]
    rw [← pullbackRightPullbackFstIso_hom_snd q ι j]
    infer_instance
  have : IsProper i := IsProper.of_comp i (pullback.snd q ι)
  have hc : IsClopen (Set.range i) :=
    ⟨i.isClosedMap.isClosed_range, IsOpenImmersion.isOpen_range i⟩
  obtain ⟨V, hV, eq⟩ :=
    exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete q ι _ hc
  change p ⁻¹' V = Set.range (pullback.snd j p) at eq
  rw [Scheme.Pullback.range_snd] at eq
  have onFibre (x : c.space) (hx : q x ∈ Set.range ι) : x ∈ V ↔ x ∈ Set.range j := by
    have mem : x ∈ Set.range p := by rw [Scheme.Pullback.range_fst]; exact hx
    obtain ⟨y, rfl⟩ := mem
    exact Set.ext_iff.mp eq y
  have sub : V ⊆ Set.range j :=
    clopen_inside_open_of_closed_fibre q hV.1 (IsOpenImmersion.isOpen_range j)
      fun x hx => (onFibre x (by rw [range_closed_immersion_field_local ι]; exact hx)).mp
  let U : X.Opens := ⟨j ⁻¹' V, hV.2.preimage j.continuous⟩
  refine ⟨U, hV.1.preimage j.continuous, ?_, ?_⟩
  · have : IsClosedImmersion (U.ι ≫ j) := by
      apply IsClosedImmersion.of_isPreimmersion
      change IsClosed (Set.range (j ∘ U.ι))
      rw [Set.range_comp, Scheme.Opens.range_ι]
      change IsClosed (j '' (j ⁻¹' V))
      rw [Set.image_preimage_eq_of_subset sub]
      exact hV.1
    rw [← hbase, ← Category.assoc]
    infer_instance
  · rw [Scheme.Pullback.range_fst]
    intro x hx
    exact (onFibre (j x) (by rw [← Scheme.Hom.comp_apply, hbase]; exact hx)).mpr ⟨x, rfl⟩

private theorem proper_after_composing_point {X S T Z : Scheme.{u}} (f : X ⟶ S)
    (g : T ⟶ S) (i : Z ⟶ T) [IsProper (pullback.snd f (i ≫ g))] :
    IsProper (pullback.snd (pullback.snd f g) i) := by
  rw [← pullbackLeftPullbackSndIso_hom_snd f g i]
  infer_instance

private theorem proper_of_clopen_with_section
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [GeometricallyConnected f]
    (e : Spec (.of R) ⟶ X) (he : e ≫ f = 𝟙 _)
    (U : X.Opens) (hc : IsClosed (U : Set X)) (hp : IsProper (U.ι ≫ f))
    (h : e (closedPoint R) ∈ U) : IsProper f := by
  have htop : U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hy := ((specializes_closedPoint (f x)).map e.continuous).mem_open U.isOpen h
    have hf : e (f x) ∈ f ⁻¹' {f x} := by
      change f (e (f x)) = f x
      rw [← Scheme.Hom.comp_apply, he]
      rfl
    exact (f.isConnected_preimage_singleton (f x)).isPreconnected.subset_isClopen
      ⟨hc, U.isOpen⟩ ⟨_, hf, hy⟩ (show x ∈ f ⁻¹' {f x} from rfl)
  subst U
  rw [← Scheme.topIso_hom] at hp
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mp hp

/-- Base change to the completion and descend universal closedness by faithful flatness. -/
theorem isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyConnected f]
    (e : Spec (CommRingCat.of R) ⟶ X) (he : e ≫ f = 𝟙 (Spec (CommRingCat.of R)))
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] [IsProper (pullback.snd f ι)] :
    IsProper f := by
  let B := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing B := AdicCompletion.isNoetherianRing _
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let g := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hg : Flat g ∧ Surjective g := by
    rw [flat_and_surjective_SpecMap_iff]
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  let i := Spec.map (CommRingCat.ofHom (residue B))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have sub : Set.range (i ≫ g) ⊆ Set.range ι := by
    rw [range_closed_immersion_field_local ι]
    rintro _ ⟨z, rfl⟩
    have hz := (range_closed_immersion_field_local i).le (Set.mem_range_self z)
    change g (i z) = closedPoint R
    rw [show i z = closedPoint B from hz]
    exact comap_closedPoint (algebraMap R B)
  obtain ⟨k, hk⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset ι (i ≫ g) sub
  have : IsProper (pullback.snd f (i ≫ g)) := by
    rw [← hk]
    apply (MorphismProperty.cancel_left_of_respectsIso @IsProper
      (pullbackLeftPullbackSndIso f ι k).hom _).mp
    rw [pullbackLeftPullbackSndIso_hom_snd]
    infer_instance
  let p := pullback.snd f g
  have : IsProper (pullback.snd p i) := proper_after_composing_point f g i
  obtain ⟨U, hc, hp, hf⟩ :=
    exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete p i
  let t : Spec (.of B) ⟶ pullback f g :=
    pullback.lift (g ≫ e) (𝟙 _) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have ht : t ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsProper p := proper_of_clopen_with_section p t ht U hc hp (by
    apply hf
    rw [Scheme.Pullback.range_fst, range_closed_immersion_field_local i]
    change (t ≫ p) (closedPoint B) = closedPoint B
    rw [ht]
    rfl)
  have : UniversallyClosed f :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := f) (g := g)
      ⟨⟨hg.2, hg.1⟩, inferInstance⟩ (inferInstanceAs (UniversallyClosed p))
  exact ⟨⟩

end AlgebraicGeometry
