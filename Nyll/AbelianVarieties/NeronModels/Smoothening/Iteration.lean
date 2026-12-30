/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Tactic.Push
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Morphisms.OpenImmersionLocalization
public import Nyll.SchemeTheory.Morphisms.ValuativeProperness
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AbelianVarieties.NeronModels.Smoothening.Charts
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AbelianVarieties.NeronModels.Smoothening.Dilatations
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.RingTheory.Dilatation.Basic
public import Nyll.SchemeTheory.RingTheory.Dilatation.UniversalProperty
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.RestrictIso
import Nyll.SchemeTheory.CategoryTheory.Pullback
import Nyll.SchemeTheory.Gluing.OpenSubschemes
import Nyll.SchemeTheory.Morphisms.OpenImmersionCriteria

/-!
# Finite smoothening by dilatations

Glue dilatations along a finite descending stratification of the special fibre.
Each step decreases the smoothness defect while preserving the generic fibre and
lifting points over index-one extensions. Iterating the decrease and restricting to
the smooth locus produces the smooth model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra
open TensorProduct IsLocalRing TopologicalSpace Topology
open NeronModelInfra.SmootheningBounds.NeronSmootheningBound (smoothnessDefect_comp_eq)
open SchemeTheory.LocalGeometry.SmoothnessDefect (finiteType_sectionsAlgebra)

universe u v w

section

namespace NeronModelInfra.SmootheningIteration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra

noncomputable section

namespace StrataGlue

open WideSpanGlue

/-- Isomorphisms on opens persist on any open base change landing there. -/
private theorem isIso_pullback_map {Z X S T : Scheme.{u}} (v : Z ⟶ X)
    (f : X ⟶ S) (ι : T ⟶ S) [IsOpenImmersion ι] (W : X.Opens)
    (iso : IsIso (v ∣_ W)) (inside : ∀ z : ↥(pullback f ι), pullback.fst f ι z ∈ W) :
    IsIso (pullback.map (v ≫ f) ι f ι v (𝟙 T) (𝟙 S) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let k := pullback.fst f ι
  have sub : k.opensRange ≤ W := by
    rintro _ ⟨z,rfl⟩
    exact inside z
  have localIso : IsIso (v ∣_ k.opensRange) := by
    apply Stacks.RestrictIso.isIso_morphismRestrict_of_le v sub
    exact iso
  have : IsIso (pullback.snd v k) :=
    (MorphismProperty.arrow_mk_iso_iff (P := MorphismProperty.isomorphisms Scheme)
      (morphismRestrictOpensRange v k)).mp localIso
  have square := IsPullback.fst_pullbackMap_of_comp_eq f (v ≫ f) ι v rfl
  rw [← square.isoPullback_hom_snd]
  infer_instance

/-- On a cover containing every fibre in a single member, it is enough to
check the diagonal on the squares of individual charts. -/
private theorem separated {Z X : Scheme.{u}} (v : Z ⟶ X) (C : Z.OpenCover)
    (sep : ∀ i, IsSeparated (C.f i ≫ v))
    (fibre : ∀ x : X, ∃ i, ∀ z : Z, v z = x → z ∈ Set.range (C.f i)) :
    IsSeparated v := by
  let sq (i : C.I₀) := pullback.map (C.f i ≫ v) (C.f i ≫ v) v v
    (C.f i) (C.f i) (𝟙 X) (Category.comp_id _) (Category.comp_id _)
  have : ∀ i, IsOpenImmersion (sq i) := fun i =>
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl
  have cover : (⨆ i, (sq i).opensRange) = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨i,hi⟩ := fibre (v (pullback.snd v v p))
    apply Opens.mem_iSup.mpr
    refine ⟨i, ?_⟩
    change p ∈ Set.range (sq i)
    unfold sq
    rw [Scheme.Pullback.range_map]
    exact ⟨hi _ (by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]),
      hi _ rfl⟩
  constructor
  apply IsZariskiLocalAtTarget.of_iSup_eq_top _ cover
  intro i
  let j := C.f i
  have : IsSeparated (j ≫ v) := sep i
  have factor : pullback.mapDesc j j v = pullback.fst j j ≫ pullback.diagonal (j ≫ v) := by
    apply pullback.hom_ext <;>
      simp only [pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
        fst_eq_snd_of_mono_eq j]
  let h := pullback_map_diagonal_isPullback j j v
  rw [MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
    (morphismRestrictOpensRange _ (sq i)),
    ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) h.isoPullback.hom,
    h.isoPullback_hom_snd]
  change IsClosedImmersion (pullback.mapDesc j j v)
  rw [factor]
  infer_instance

/-- Glue all layers simultaneously over a common open. Outside that open, a
point of the base belongs to at most one layer. -/
private theorem assemble {J : Type u} [Nonempty J] [Finite J] {X : Scheme.{u}}
    (G : X.Opens) (A : J → Set X)
    (unique : ∀ i j x, x ∈ A i → x ∈ A j → x ∉ G → i = j)
    (D : J → Scheme.{u}) (p : ∀ i, D i ⟶ X)
    (compact : ∀ i, CompactSpace (D i)) (sep : ∀ i, IsSeparated (p i))
    (finite : ∀ i, LocallyOfFiniteType (p i)) (iso : ∀ i, IsIso (p i ∣_ G))
    (image : ∀ i x, p i x ∈ A i) :
    ∃ (Z : Scheme.{u}) (v : Z ⟶ X) (j : ∀ i, D i ⟶ Z),
      IsSeparated v ∧ LocallyOfFiniteType v ∧ CompactSpace Z ∧
      (∀ i, IsOpenImmersion (j i)) ∧ (∀ i, j i ≫ v = p i) ∧
      (∀ i z, v z ∈ A i → z ∈ Set.range (j i)) := by
  let c (i : J) := inv (p i ∣_ G) ≫ (p i ⁻¹ᵁ G).ι
  have : ∀ i, IsOpenImmersion (c i) := fun i => by unfold c; infer_instance
  have compat (i : J) : c i ≫ p i = G.ι := by
    unfold c
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let Z := glued D c
  let j := WideSpanGlue.ι D c
  let v := WideSpanGlue.desc D c p G.ι compat
  have fac (i : J) : j i ≫ v = p i := ι_desc D c p _ compat i
  have joint : ∀ z : Z, ∃ i, z ∈ Set.range (j i) := ι_jointly_surjective D c
  have covers (i : J) (z : Z) (hz : v z ∈ A i) : z ∈ Set.range (j i) := by
    obtain ⟨k,y,rfl⟩ := joint z
    rw [← Scheme.Hom.comp_apply, fac] at hz
    by_cases h : p k y ∈ G
    · let a : ((p k ⁻¹ᵁ G) : Scheme.{u}) := ⟨y,h⟩
      refine ⟨c i ((p k ∣_ G) a), ?_⟩
      change ((p k ∣_ G) ≫ c i ≫ j i) a = _
      have common : c i ≫ j i = c k ≫ j k := glue_condition D c i k
      rw [common]
      unfold c
      rw [Category.assoc, IsIso.hom_inv_id_assoc]
      rfl
    · rw [unique i k _ hz (image k y) h]
      exact ⟨y,rfl⟩
  refine ⟨Z, v, j, ?_, ?_, ?_, fun i => inferInstanceAs (IsOpenImmersion (WideSpanGlue.ι D c i)),
    fac, covers⟩
  · apply separated v (chartCover D c)
    · intro i
      change J at i
      change IsSeparated (j i ≫ v)
      rw [fac]
      exact sep i
    · intro x
      by_cases h : ∃ i, x ∈ A i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, fun z hz => covers i z (hz.symm ▸ hi)⟩
      obtain ⟨i⟩ := ‹Nonempty J›
      refine ⟨i, fun z hz => False.elim (h ?_)⟩
      obtain ⟨k,y,rfl⟩ := joint z
      rw [← Scheme.Hom.comp_apply, fac] at hz
      exact ⟨k, hz ▸ image k y⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
    apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (chartCover D c)
    intro i
    change J at i
    change LocallyOfFiniteType (j i ≫ v)
    rw [fac]
    exact finite i
  · have all : (Set.univ : Set Z) = ⋃ i, Set.range (j i) :=
      (Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr (joint z)).symm
    rw [← isCompact_univ_iff, all]
    exact isCompact_iUnion fun i => isCompact_range (j i).continuous

private theorem range_subset_of_apply_closedPoint_mem {X : Scheme.{u}} {R' : Type u} [CommRing R']
    [IsLocalRing R']
    {W : X.Opens} (x : Spec (CommRingCat.of R') ⟶ X)
    (hx : x (IsLocalRing.closedPoint R') ∈ W) : Set.range x ⊆ Set.range W.ι := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact (IsLocalRing.specializes_closedPoint t).mem_open (x ⁻¹ᵁ W).isOpen hx

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

private structure Leaf (G : X.Opens) where
  D : Scheme.{u}
  p : D ⟶ X
  compact : CompactSpace D
  sep : IsSeparated p
  finite : LocallyOfFiniteType p
  iso : IsIso (p ∣_ G)

private def Displays {Z : Scheme.{u}} (v : Z ⟶ X) (Y : Set X)
    (U : X.Opens) (aff : IsAffineOpen U) (π : R) : Prop :=
  let A := Γ(X, U)
  let : Algebra R A := f.sectionsAlgebra U
  let I := PrimeSpectrum.vanishingIdeal (aff.primeIdealOf '' {z : U | z.val ∈ Y})
  let B := AffineDilatation.Ring I (algebraMap R A π)
  ∃ j : Spec (.of B) ⟶ Z, IsOpenImmersion j ∧
    j ≫ v = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ aff.fromSpec ∧
    ∀ z : Z, v z ∈ Y → v z ∈ U → z ∈ Set.range j

private theorem layers [LocallyOfFiniteType f] [QuasiCompact f] (π : R)
    (hp : maximalIdeal R = Ideal.span {π}) (t : ℕ) (Y : ℕ → Set X) (cl : ∀ i, IsClosed (Y i))
    (descend : ∀ i, Y (i + 1) ⊆ Y i) (special : ∀ x ∈ Y 0, f x = closedPoint R) :
    ∃ (Z : Scheme.{u}) (v : Z ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType v ∧ CompactSpace Z ∧
      IsIso (v ∣_ ⟨(Y 0)ᶜ, (cl 0).isOpen_compl⟩) ∧
      ∀ i, i < t → ∀ (U : X.Opens) (aff : IsAffineOpen U), (∀ x ∈ U, x ∉ Y (i + 1)) →
        Displays f v (Y i) U aff π := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let C (i : ℕ) : X.Opens := ⟨(Y i)ᶜ, (cl i).isOpen_compl⟩
  let G := f ⁻¹ᵁ (⟨{closedPoint R}ᶜ, (isClosed_singleton_closedPoint R).isOpen_compl⟩ :
    (Spec (.of R)).Opens)
  have anti := antitone_nat_of_succ_le descend
  have vert (i : ℕ) (x : X) (h : x ∈ Y i) := special x (anti (Nat.zero_le i) h)
  have sub (i : ℕ) : G ≤ C i := fun x h hx => h (vert i x hx)
  let outer : Leaf G := ⟨(C 0).toScheme, (C 0).ι,
    QuasiCompact.compactSpace_of_compactSpace (C 0).ι, inferInstance, inferInstance,
    (C 0).ι.isIso_morphismRestrict_of_le_opensRange G
      (by rw [Scheme.Opens.opensRange_ι]; exact sub 0)⟩
  have piece (i : ℕ) : ∃ L : Leaf G,
      (∀ z : L.D, L.p z ∈ G ∨ (L.p z ∈ Y i ∧ L.p z ∉ Y (i + 1))) ∧
      ∀ (U : X.Opens) (aff : IsAffineOpen U), (∀ x ∈ U, x ∉ Y (i + 1)) →
        Displays f L.p (Y i) U aff π := by
    obtain ⟨D, p, affine, ft, generic, centre, charts⟩ :=
      exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
        f (Y i) (cl i) (vert i)
    let V := p ⁻¹ᵁ C (i + 1)
    have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
    have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace p
    have iso : IsIso ((V.ι ≫ p) ∣_ G) := by
      have right : IsIso (p ∣_ G) := generic G fun _ h => h
      have left : IsIso (V.ι ∣_ (p ⁻¹ᵁ G)) :=
        V.ι.isIso_morphismRestrict_of_le_opensRange _ (by
          rw [Scheme.Opens.opensRange_ι]
          exact p.preimage_mono (sub _))
      rw [morphismRestrict_comp]
      exact IsIso.comp_isIso' left right
    refine ⟨⟨V.toScheme, V.ι ≫ p, QuasiCompact.compactSpace_of_compactSpace V.ι,
      inferInstance, inferInstance, iso⟩, ?_, ?_⟩
    · intro z
      by_cases h : f (p z.val) = closedPoint R
      · exact Or.inr ⟨centre _ h, z.property⟩
      exact Or.inl h
    intro U aff hu
    obtain ⟨e, he⟩ := charts U aff π hp
    have le : p ⁻¹ᵁ U ≤ V := fun x hx => hu (p x) hx
    refine ⟨e.inv ≫ D.homOfLE le, IsOpenImmersion.comp e.inv (D.homOfLE le), ?_, ?_⟩
    · change (e.inv ≫ D.homOfLE le) ≫ V.ι ≫ p = _
      rw [Category.assoc, ← Category.assoc _ V.ι, Scheme.homOfLE_ι, he, Iso.inv_hom_id_assoc]
      rfl
    · intro z _ hz
      let d : ((p ⁻¹ᵁ U) : Scheme.{u}) := ⟨z.val, hz⟩
      refine ⟨e.hom d, ?_⟩
      change (e.hom ≫ e.inv ≫ D.homOfLE le) d = z
      rw [Iso.hom_inv_id_assoc]
      exact Scheme.homOfLE_apply' le z.val hz
  choose L region display using piece
  let J := Option (ULift.{u} (Fin t))
  let leaf : J → Leaf G
    | none => outer
    | some i => L i.down.val
  let A : J → Set X
    | none => (Y 0)ᶜ
    | some i => {x | x ∈ G ∨ x ∈ Y i.down.val ∧ x ∉ Y (i.down.val + 1)}
  have image (i : J) (z : (leaf i).D) : (leaf i).p z ∈ A i := by
    cases i with
    | none => exact z.property
    | some i => exact region _ z
  have unique (i j : J) (x : X) (hi : x ∈ A i) (hj : x ∈ A j) (hx : x ∉ G) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (hi (anti (Nat.zero_le _) (Or.resolve_left hj hx).1)).elim
    · exact (hj (anti (Nat.zero_le _) (Or.resolve_left hi hx).1)).elim
    · rename_i k l
      obtain ⟨ki, ko⟩ := Or.resolve_left hi hx
      obtain ⟨li, lo⟩ := Or.resolve_left hj hx
      rcases lt_trichotomy k.down.val l.down.val with lt | eq | gt
      · exact (ko (anti lt li)).elim
      · exact congrArg some (ULift.ext (Fin.ext eq))
      · exact (lo (anti gt ki)).elim
  obtain ⟨Z,v,j,sep,ft,qc,opened,eq,covers⟩ :=
    assemble G A unique (fun i => (leaf i).D) (fun i => (leaf i).p)
      (fun i => (leaf i).compact) (fun i => (leaf i).sep) (fun i => (leaf i).finite)
      (fun i => (leaf i).iso) image
  refine ⟨Z,v,sep,ft,qc,?_,?_⟩
  · apply isIso_morphismRestrict_of_isOpenImmersion_of_range_eq v (C 0) (j none) (eq none)
    exact Set.Subset.antisymm (by
      rintro _ ⟨z,rfl⟩
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, eq]
      exact image none z) (fun z hz => covers none z hz)
  · intro i hi U aff hu
    let k : J := some ⟨⟨i,hi⟩⟩
    obtain ⟨a, openA, fac, hit⟩ := display i U aff hu
    refine ⟨a ≫ j k, inferInstance, by rw [Category.assoc, eq]; exact fac, ?_⟩
    intro z hz hzU
    obtain ⟨d,rfl⟩ := covers k z (Or.inr ⟨hz, hu _ hzU⟩)
    rw [← Scheme.Hom.comp_apply, eq] at hz hzU
    obtain ⟨q,rfl⟩ := hit d hz hzU
    exact ⟨q,rfl⟩

private theorem findLayer (t : ℕ) (Y : ℕ → Set X) (empty : Y t = ∅) (x : X)
    (hx : x ∈ Y 0) : ∃ i < t, x ∈ Y i ∧ x ∉ Y (i+1) := by
  by_contra none
  have all (i : ℕ) (hi : i ≤ t) : x ∈ Y i := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      by_contra miss
      exact none ⟨i, hi, ih (Nat.le_of_succ_le hi), miss⟩
  exact Set.notMem_empty x (empty ▸ all t le_rfl)

end StrataGlue
end
end NeronModelInfra.SmootheningIteration
end

section

namespace NeronModelInfra

/-- The stratification only needs the points represented over index-one
extensions and finite type. Smoothness of the generic fibre enters later. -/
private theorem stratifySpecialPoints
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (t : ℕ) (Y : ℕ → Set X), (∀ i, IsClosed (Y i)) ∧ (∀ i, Y (i + 1) ⊆ Y i) ∧ Y t = ∅ ∧
      (∀ y ∈ Y 0, f y = IsLocalRing.closedPoint R) ∧ (∀ y ∈ Y 0, y ∉ (f.smoothLocus : Set X)) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          x.val (IsLocalRing.closedPoint R') ∉ (f.smoothLocus : Set X) →
          x.val (IsLocalRing.closedPoint R') ∈ Y 0) ∧
      (∀ (i : ℕ), i < t → ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
        [Algebra R R'] [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          x.val (IsLocalRing.closedPoint R') ∈ Y i →
            x.val (IsLocalRing.closedPoint R') ∉ Y (i + 1) →
          ∃ (U : X.Opens) (hU : IsAffineOpen U) (hxU : x.val (IsLocalRing.closedPoint R') ∈ U),
            (∀ y ∈ (U : Set X), y ∉ Y (i + 1)) ∧
            let : Algebra R Γ(X, U) :=
              ((X.presheaf.map (homOfLE le_top).op).hom.comp
                (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
            let J : Ideal Γ(X, U) :=
              PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈
                Y i})
            (∀ g : Γ(X, U),
              (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R'']
                [Algebra R R'']
                [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
                ∀ c : Γ(X, U) →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
                  g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J) ∧
            (∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
              𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨x.val (IsLocalRing.closedPoint R'),
                hxU⟩).asIdeal →
              (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
                [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
                Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
              (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
                Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R]))) := by
  classical
  let represented : Set X := {y | ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S)
    (_ : IsDiscreteValuationRing S) (_ : Algebra R S) (_ : IsLocalHom (algebraMap R S))
    (_ : IsIndexOneExtension R S)
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) f),
      a.val (closedPoint S) = y}
  let bad := represented \ (f.smoothLocus : Set X)
  let regular (C : Set X) : Set X := {y | ∃ (U : X.Opens) (aff : IsAffineOpen U) (mem : y ∈ U),
    let : Algebra R Γ(X, U) := f.sectionsAlgebra U
    let J := PrimeSpectrum.vanishingIdeal (aff.primeIdealOf '' {z : U | z.val ∈ C})
    ∀ (q : Ideal (Γ(X, U) ⧸ J)) [q.IsPrime],
      q.comap (Ideal.Quotient.mk J) = (aff.primeIdealOf ⟨y, mem⟩).asIdeal →
      (∀ [Algebra (ResidueField R) (Γ(X, U) ⧸ J)]
        [IsScalarTower R (ResidueField R) (Γ(X, U) ⧸ J)], Algebra.IsSmoothAt (ResidueField R) q) ∧
      (⟨q, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈ Module.freeLocus (Γ(X, U) ⧸ J)
        ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])}
  -- Reinsert every represented point of the closure before each cut. This
  -- makes the chart property hold immediately for all points of a layer.
  let cut (S : Set X) := (bad ∩ closure S) \ regular (closure S)
  let S (i : ℕ) := cut^[i] bad
  let C (i : ℕ) : TopologicalSpace.Closeds X := ⟨closure (S i), isClosed_closure⟩
  have succ_eq (i : ℕ) : S (i + 1) = cut (S i) := Function.iterate_succ_apply' cut i bad
  have down (i : ℕ) : C (i + 1) ≤ C i := by
    change closure (S (i + 1)) ⊆ closure (S i)
    rw [succ_eq]
    exact closure_minimal (fun _ h => h.1.2) isClosed_closure
  have subset (i : ℕ) : S i ⊆ bad := by
    cases i with
    | zero => exact Set.Subset.rfl
    | succ n => rw [succ_eq]; exact fun _ h => h.1.1
  have pts (i : ℕ) : S i ⊆ represented := fun _ h => (subset i h).1
  have special (i : ℕ) : ∀ y ∈ S i, f y = closedPoint R := by
    intro y hy
    obtain ⟨A, _, _, _, _, _, _, a, rfl⟩ := pts i hy
    change (a.val ≫ f) (closedPoint A) = _
    rw [a.property]
    exact IsLocalRing.comap_closedPoint (algebraMap R A)
  have fibre (i : ℕ) : ∀ y ∈ closure (S i), f y = closedPoint R := by
    have closed : IsClosed ({closedPoint R} : Set (Spec (.of R))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (IsLocalRing.maximalIdeal.isMaximal R)
    exact closure_minimal (show S i ⊆ f ⁻¹' {closedPoint R} from special i)
      (closed.preimage f.continuous)
  have singular (i : ℕ) : closure (S i) ⊆ (f.smoothLocus : Set X)ᶜ :=
    closure_minimal (fun _ h => (subset i h).2) f.smoothLocus.is_open'.isClosed_compl
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  obtain ⟨_, ⟨n, rfl⟩, minimal⟩ := wellFounded_lt.has_min (Set.range C) ⟨C 0, 0, rfl⟩
  have empty : closure (S n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨_, ⟨U, aff, rfl⟩, mem, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    obtain ⟨V, sub, hit, desc⟩ := exists_opens_inter_closure_eq_setOf_isSmoothAt_and_mem_freeLocus
      f (S n) (fun _ h => pts n h) (special n) U aff
    obtain ⟨z, hz, hv⟩ := hit ⟨y, hy, mem⟩
    have avoid : closure (S (n + 1)) ⊆ (V : Set X)ᶜ := by
      rw [succ_eq]
      apply closure_minimal _ V.is_open'.isClosed_compl
      exact fun t h ht => h.2 ⟨U, aff, sub ht, (desc t (sub ht) h.1.2).mp ht⟩
    apply minimal (C (n + 1)) ⟨n + 1, rfl⟩
    exact lt_of_le_not_ge (down n) fun back => avoid (back hz) hv
  refine ⟨n, fun i => closure (S i), fun _ => isClosed_closure, down, empty,
    fibre 0, fun _ h => singular 0 h, ?_, ?_⟩
  · intro A _ _ _ _ _ index a ha
    exact subset_closure (show a.val (closedPoint A) ∈ bad from
      ⟨⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        index, a, rfl⟩, ha⟩)
  intro i _ A _ _ _ _ _ index a here outside
  let y := a.val (closedPoint A)
  have ok : y ∈ regular (closure (S i)) := by
    by_contra h
    apply outside
    apply subset_closure
    rw [succ_eq]
    exact ⟨⟨⟨⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      index, a, rfl⟩, singular i here⟩, here⟩, h⟩
  obtain ⟨U, aff, mem, good⟩ := ok
  let V : X.Opens := ⟨(closure (S (i + 1)))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨r, sub, hr⟩ := aff.exists_basicOpen_le (⟨y, outside⟩ : V) mem
  refine ⟨X.basicOpen r, aff.basicOpen r, hr, fun _ h => sub h, ?_, ?_⟩
  · exact mem_vanishingIdeal_closure_of_forall_indexOne_algHom f (S i)
      (fun _ h => pts i h) _ (aff.basicOpen r)
  · exact isSmoothAt_and_mem_freeLocus_basicOpen_of_isSmoothAt_of_mem_freeLocus
      f (closure (S i)) (fibre i) U aff r y mem hr good

end NeronModelInfra
end

section

namespace NeronModelInfra

open NeronModelInfra.SmootheningIteration
open SchemeTheory.ValuativeProperness.NormalCompactification

private theorem decreaseDefect
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    : ∃ (X₁ : Scheme.{u}) (v : X₁ ⟶ X),
      IsSeparated v ∧ LocallyOfFiniteType (v ≫ f) ∧ QuasiCompact (v ≫ f) ∧
      IsIso (pullback.map (v ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R
        K) v
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
            x₁.val ≫ v = x.val) ∧
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (v ≫ f),
          smoothnessDefect (v ≫ f) x₁.val + 1 ≤ max 1 (smoothnessDefect f (x₁.val ≫ v)))  := by
  classical
  obtain ⟨t, Y, hYc, hanti, hYt, hYs, hYsm, hY0, hchart⟩ :=
    stratifySpecialPoints f
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨X₁,v,hsep,hlft,compact,hisoY,hW⟩ :=
    StrataGlue.layers f p hp.maximalIdeal_eq t Y hYc hanti hYs
  let C : X.Opens := ⟨(Y 0)ᶜ, (hYc 0).isOpen_compl⟩
  refine ⟨X₁,v,hsep,inferInstance,quasiCompact_of_compactSpace _,?_,?_,?_⟩
  · apply StrataGlue.isIso_pullback_map v f _ C hisoY
    intro z hz
    have mem : f (pullback.fst f (specGenericFibreInclusion R K) z) ∈
        Set.range (specGenericFibreInclusion R K) :=
      ⟨pullback.snd f _ z,
        by rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩
    rw [range_specGenericFibreInclusion_eq_basicOpen R K hp, hYs _ hz] at mem
    have h : p ∉ maximalIdeal R := mem
    exact h (hp.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self p)
  · intro S _ _ _ _ _ index x
    let s := x.val (closedPoint S)
    suffices ∃ y : Spec (.of S) ⟶ X₁, y ≫ v = x.val by
      obtain ⟨y,hy⟩ := this
      exact ⟨⟨y, by rw [← Category.assoc, hy]; exact x.property⟩, hy⟩
    by_cases inY : s ∈ Y 0
    case neg =>
      have : IsIso (v ∣_ C) := hisoY
      have inside := StrataGlue.range_subset_of_apply_closedPoint_mem (W := C) x.val inY
      refine ⟨IsOpenImmersion.lift C.ι x.val inside ≫ inv (v ∣_ C) ≫ (v ⁻¹ᵁ C).ι, ?_⟩
      rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
        IsOpenImmersion.lift_fac]
    obtain ⟨i,hi,here,away⟩ := StrataGlue.findLayer t Y hYt s inY
    obtain ⟨U,aff,mem,sub,_⟩ := hchart i hi S index x here away
    obtain ⟨j,_,square,_⟩ := hW i hi U aff sub
    let A := Γ(X,U)
    let : Algebra R A := f.sectionsAlgebra U
    let I := PrimeSpectrum.vanishingIdeal (aff.primeIdealOf '' {z : U | z.val ∈ Y i})
    let a := algebraMap R A p
    have inside : Set.range x.val ⊆ Set.range aff.fromSpec := by
      rw [aff.range_fromSpec, ← Scheme.Opens.range_ι]
      exact StrataGlue.range_subset_of_apply_closedPoint_mem x.val mem
    obtain ⟨φ,eq⟩ := Spec.map_surjective (IsOpenImmersion.lift aff.fromSpec x.val inside)
    have fac : Spec.map φ ≫ aff.fromSpec = x.val := by rw [eq, IsOpenImmersion.lift_fac]
    have scalar : CommRingCat.ofHom (algebraMap R A) ≫ φ =
        CommRingCat.ofHom (algebraMap R S) := by
      apply Spec.map_injective
      have base : Spec.map (CommRingCat.ofHom (algebraMap R A)) = aff.fromSpec ≫ f :=
        Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp f aff
      rw [Spec.map_comp, base, ← Category.assoc, fac, x.property]
    let : Algebra A S := φ.hom.toAlgebra
    have val : algebraMap A S a = algebraMap R S p :=
      congrArg (fun m : CommRingCat.of R ⟶ CommRingCat.of S => m.hom p) scalar
    have irr : Irreducible (algebraMap A S a) := by
      rw [val, IsDiscreteValuationRing.irreducible_iff_uniformizer, ← index.map_maximalIdeal,
        hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    have reg : IsSMulRegular S a := by
      intro y z h
      change a • y = a • z at h
      rw [Algebra.smul_def, Algebra.smul_def] at h
      exact mul_left_cancel₀ irr.ne_zero h
    have div : I.map (algebraMap A S) ≤ Ideal.span {algebraMap A S a} := by
      rw [← irr.maximalIdeal_eq, Ideal.map_le_iff_le_comap]
      have point : Spec.map φ (closedPoint S) = aff.primeIdealOf ⟨s,mem⟩ := by
        apply aff.fromSpec.isOpenEmbedding.injective
        change (Spec.map φ ≫ aff.fromSpec) (closedPoint S) = _
        rw [fac, aff.fromSpec_primeIdealOf]
      change I ≤ (Spec.map φ (closedPoint S) : PrimeSpectrum A).asIdeal
      rw [point]
      exact fun r hr => (PrimeSpectrum.mem_vanishingIdeal _ _).mp hr _ ⟨⟨s,mem⟩,here,rfl⟩
    obtain ⟨⟨ψ⟩,_⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a reg div
    refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j, ?_⟩
    rw [Category.assoc, square, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    refine Eq.trans ?_ fac
    exact congrArg (fun r : A →+* S => Spec.map (CommRingCat.ofHom r) ≫ aff.fromSpec)
      ψ.comp_algebraMap
  intro S _ _ _ _ _ index y
  let x := schemeHomOverComp y (⟨v, rfl⟩ : SchemeHomOver (v ≫ f) f)
  let s := x.val (closedPoint S)
  by_cases hs : s ∈ Y 0
  case neg =>
    let V : X.Opens := ⟨(Y 0)ᶜ, (hYc 0).isOpen_compl⟩
    have : IsIso (v ∣_ V) := hisoY
    have : IsIso (v.stalkMap (y.val (closedPoint S))) :=
      isIso_stalkMap_of_isIso_morphismRestrict v V _ hs
    have closed : s ∈ f.smoothLocus := Classical.byContradiction fun h => hs (hY0 S index x h)
    have generic : x.val (⊥ : PrimeSpectrum S) ∈ f.smoothLocus :=
      ((IsLocalRing.specializes_closedPoint _).map x.val.continuous).mem_open
        f.smoothLocus.is_open' closed
    have zero := (smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus
      f x.val generic).mpr closed
    rw [smoothnessDefect_comp_eq v f y.val]
    change smoothnessDefect f x.val + 1 ≤ max 1 (smoothnessDefect f x.val)
    rw [zero, zero_add]
    exact le_max_left _ _
  obtain ⟨i,hi,atI,away⟩ := StrataGlue.findLayer t Y hYt s hs
  obtain ⟨U, aff, mem, sub, van, good⟩ := hchart i hi S index x atI away
  obtain ⟨j,openJ,square,covers⟩ := hW i hi U aff sub
  let A := Γ(X, U)
  let : Algebra R A := f.sectionsAlgebra U
  have : Algebra.FiniteType R A := finiteType_sectionsAlgebra f U aff
  let I := PrimeSpectrum.vanishingIdeal (aff.primeIdealOf '' {z : U | z.val ∈ Y i})
  let B := AffineDilatation.Ring I (algebraMap R A p)
  have base : Spec.map (CommRingCat.ofHom (algebraMap R A)) = aff.fromSpec ≫ f :=
    Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp f aff
  have total : j ≫ v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Category.assoc, square, Category.assoc, ← base, IsScalarTower.algebraMap_eq R A B,
      CommRingCat.ofHom_comp, Spec.map_comp]
  -- Lift once, then restrict the algebra homomorphism along A → B.
  have range : Set.range y.val ⊆ Set.range j := by
    have r := StrataGlue.range_subset_of_apply_closedPoint_mem (W := j.opensRange)
      y.val (covers _ atI mem)
    rwa [Scheme.Opens.range_ι] at r
  let z := IsOpenImmersion.lift j y.val range
  have zj : z ≫ j = y.val := IsOpenImmersion.lift_fac _ _ _
  have hov : CommRingCat.ofHom (algebraMap R B) ≫ Spec.preimage z =
      CommRingCat.ofHom (algebraMap R S) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← total, ← Category.assoc, zj, y.property]
  let ψ : B →ₐ[R] S := { (Spec.preimage z).hom with commutes' := ConcreteCategory.congr_hom hov }
  let φ := ψ.comp (IsScalarTower.toAlgHom R A B)
  have ps : Spec.map (CommRingCat.ofHom ψ.toRingHom) = z := Spec.map_preimage z
  have factor : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ aff.fromSpec = x.val := by
    change Spec.map (CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom ψ.toRingHom) ≫
      aff.fromSpec = y.val ≫ v
    rw [Spec.map_comp, ps, Category.assoc, ← square, ← Category.assoc, zj]
  let P := (aff.primeIdealOf ⟨s, mem⟩).asIdeal
  have eval : P = (maximalIdeal S).comap φ := by
    have eq : aff.primeIdealOf ⟨s, mem⟩ = Spec.map (CommRingCat.ofHom φ.toRingHom)
        (closedPoint S) := by
      apply aff.fromSpec.isOpenEmbedding.injective
      change _ = (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ aff.fromSpec) (closedPoint S)
      rw [aff.fromSpec_primeIdealOf, factor]
    exact congrArg PrimeSpectrum.asIdeal eq
  have contained : I ≤ P := fun a ha =>
    (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ ⟨⟨s, mem⟩, atI, rfl⟩
  let Q := P.map (Ideal.Quotient.mk I)
  have : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact contained)
  have comap : Q.comap (Ideal.Quotient.mk I) = P := by
    unfold Q
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr contained]
  have hpI : algebraMap R A p ∈ I := by
    rw [PrimeSpectrum.mem_vanishingIdeal]
    rintro _ ⟨w, hw, rfl⟩
    exact (Dilatations.Construction.AffineCharts.sec_mem_asIdeal_iff f aff hp.maximalIdeal_eq
      w.val w.property).mpr (hYs _ ((antitone_nat_of_succ_le hanti (Nat.zero_le i)) hw))
  have residue : maximalIdeal R ≤ I.comap (algebraMap R A) := by
    rw [hp.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
    exact hpI
  let resAlg : Algebra (ResidueField R) (A ⧸ I) :=
    (Ideal.quotientMap I (algebraMap R A) residue).toAlgebra
  have tower : IsScalarTower R (ResidueField R) (A ⧸ I) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨sm, free⟩ := good Q comap
  have drop := @smoothnessDefect_affineDilatation_add_one_le_of_isSmoothAt_of_mem_freeLocus
    R _ _ _ p hp.maximalIdeal_eq A _ _ _ I hpI resAlg tower van S _ _ _ _ _ index φ Q _
    (comap.trans eval) (@sm resAlg tower) free ψ (fun _ => rfl)
  have left : smoothnessDefect (v ≫ f) y.val =
      smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom ψ.toRingHom)) := by
    rw [ps, ← total, smoothnessDefect_comp_eq j (v ≫ f) z, zj]
  rw [left]
  change _ ≤ max 1 (smoothnessDefect f x.val)
  rw [← factor, ← smoothnessDefect_comp_eq aff.fromSpec f _, ← base]
  exact drop

end NeronModelInfra
end

section

namespace NeronModelInfra

open NeronModelInfra.SmootheningIteration

theorem
    exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (X' : Scheme.{u}) (u : X' ⟶ X),
      Smooth (u ≫ f) ∧ QuasiCompact (u ≫ f) ∧ IsSeparated u ∧
      IsIso (pullback.map (u ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R
        K) u
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ f), x'.val ≫ u
            = x.val := by
  -- Keep all arrows over the original model. This avoids reassociating
  -- pullback diagrams after each dilatation.
  let Stage (n : ℕ) : Prop := ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of R)) (u : SchemeHomOver g f),
    LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsSeparated u.val ∧
    IsIso (genericFibreRestrict R K f g u).val ∧
    (∀ (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
      [IsLocalHom (algebraMap R S)], IsIndexOneExtension R S →
      ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) f,
        ∃ y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) g,
          y.val ≫ u.val = x.val) ∧
    ∀ (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
      [IsLocalHom (algebraMap R S)], IsIndexOneExtension R S →
      ∀ y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) g,
        smoothnessDefect g y.val ≤ n
  have generic {Y : Scheme.{u}} {g : Y ⟶ Spec (.of R)} (u : SchemeHomOver g f)
      [IsIso (genericFibreRestrict R K f g u).val] :
      Smooth (pullback.snd g (specGenericFibreInclusion R K)) := by
    rw [← genericFibreRestrict_coe_comp_snd R K f g u]
    infer_instance
  have step (n : ℕ) : Stage (n + 1) → Stage n := by
    rintro ⟨Y, g, u, ft, qc, sep, iso, lift, bound⟩
    obtain ⟨Z, v, sv, fv, qv, iv, lv, drop⟩ :=
      decreaseDefect K g
    let w : SchemeHomOver (v ≫ g) g := ⟨v, rfl⟩
    have : IsIso (genericFibreRestrict R K g (v ≫ g) w).val := by
      rw [genericFibreRestrict_coe_eq_pullbackMap _ _ w (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)]
      exact iv
    refine ⟨Z, v ≫ g, schemeHomOverComp w u, fv, qv,
      inferInstanceAs (IsSeparated (v ≫ u.val)), ?_, ?_, ?_⟩
    · rw [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_coe]
      infer_instance
    · intro S _ _ _ _ _ e x
      obtain ⟨y, hy⟩ := lift S e x
      obtain ⟨z, hz⟩ := lv S e y
      exact ⟨z, by change z.val ≫ v ≫ u.val = x.val; rw [← Category.assoc, hz, hy]⟩
    · intro S _ _ _ _ _ e z
      have old := bound S e (schemeHomOverComp z w)
      rw [Nat.cast_succ] at old
      exact (WithTop.add_le_add_iff_right (show (1 : ℕ∞) ≠ ⊤ from WithTop.one_ne_top)).mp
        ((drop S e z).trans (max_le (le_add_of_nonneg_left bot_le) old))
  have terminal : Stage 0 := by
    obtain ⟨n, h⟩ := exists_forall_smoothnessDefect_le_of_smooth_pullback_snd K f hK
    have start : Stage n := by
      refine ⟨X, f, schemeHomOverId f, inferInstance, inferInstance,
        inferInstanceAs (IsSeparated (𝟙 X)), ?_, ?_, ?_⟩
      · rw [genericFibreRestrict_schemeHomOverId]
        exact inferInstanceAs (IsIso (𝟙 (pullback f (specGenericFibreInclusion R K))))
      · exact fun _ _ _ _ _ _ _ x => ⟨x, Category.comp_id _⟩
      · exact fun S _ _ _ _ _ e => h S e.map_maximalIdeal
    clear h
    induction n with
    | zero => exact start
    | succ n ih => exact ih (step n start)
  obtain ⟨Y, g, u, ft, qc, sep, iso, lift, bound⟩ := terminal
  let V := g.smoothLocus
  let j : SchemeHomOver (V.ι ≫ g) g := ⟨V.ι, rfl⟩
  have smooth := generic u
  have : IsNoetherianRing (CommRingCat.of R) := inferInstanceAs (IsNoetherianRing R)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Y := ⟨⟩
  have : CompactSpace (V : Scheme.{u}) := NoetherianSpace.compactSpace (V : Set Y)
  have all : ∀ z, pullback.fst g (specGenericFibreInclusion R K) z ∈ V := by
    have eq := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback g (specGenericFibreInclusion R K))
      (Or.inr (inferInstance : Flat (specGenericFibreInclusion R K)))
    rw [Scheme.Hom.smoothLocus_eq_top] at eq
    exact fun z => eq.le
      (show z ∈ (⊤ : (pullback g (specGenericFibreInclusion R K)).Opens) from trivial)
  have : IsIso (genericFibreRestrict R K g (V.ι ≫ g) j).val := by
    rw [genericFibreRestrict_coe_eq_pullbackMap _ _ j (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)]
    exact StrataGlue.isIso_pullback_map V.ι g _ V
      (V.ι.isIso_morphismRestrict_of_le_opensRange V (by rw [Scheme.Opens.opensRange_ι])) all
  have total : IsIso (genericFibreRestrict R K f (V.ι ≫ g) (schemeHomOverComp j u)).val := by
    rw [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_coe]
    infer_instance
  have convertIso {Z : Scheme.{u}} {p : Z ⟶ Spec (.of R)} (a : SchemeHomOver p f)
      (h : IsIso (genericFibreRestrict R K f p a).val) :
      IsIso (pullback.map (a.val ≫ f) (specGenericFibreInclusion R K) f
        (specGenericFibreInclusion R K) a.val (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    rcases a with ⟨a, rfl⟩
    rw [genericFibreRestrict_coe_eq_pullbackMap _ _ _ (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)] at h
    exact h
  refine ⟨V, V.ι ≫ u.val, ?_, (quasiCompact_iff_compactSpace _).mpr inferInstance,
    inferInstance, convertIso (schemeHomOverComp j u) total, ?_⟩
  · rw [Category.assoc, u.property, ← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self V
  · intro S _ _ _ _ _ e x
    obtain ⟨y, hy⟩ := lift S e x
    have zero : smoothnessDefect g y.val = 0 :=
      nonpos_iff_eq_zero.mp (by simpa only [Nat.cast_zero] using bound S e y)
    have gen : y.val (⊥ : PrimeSpectrum S) ∈ g.smoothLocus := by
      obtain ⟨π,irr⟩ := IsDiscreteValuationRing.exists_irreducible R
      have base : Irreducible (algebraMap R S π) := by
        rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← e.map_maximalIdeal,
          irr.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
      have mem : g (y.val (⊥ : PrimeSpectrum S)) ∈ Set.range (specGenericFibreInclusion R K) := by
        change (y.val ≫ g) (⊥ : PrimeSpectrum S) ∈ _
        rw [y.property, range_specGenericFibreInclusion_eq_basicOpen R K irr]
        exact base.ne_zero
      obtain ⟨q, eq⟩ := mem
      obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := g) (g := specGenericFibreInclusion R K) _ q eq.symm
      exact hz ▸ all z
    have closed := (smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus
      g y.val gen).mp zero
    have range := StrataGlue.range_subset_of_apply_closedPoint_mem (W := V) y.val closed
    let z := IsOpenImmersion.lift V.ι y.val range
    have hz : z ≫ V.ι = y.val := IsOpenImmersion.lift_fac _ _ _
    have hz' : z ≫ V.ι ≫ u.val = x.val := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u.val) hz).trans hy)
    exact ⟨⟨z, by rw [← Category.assoc, hz', x.property]⟩, hz'⟩

end NeronModelInfra
end
