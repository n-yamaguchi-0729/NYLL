/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.SchemeTheory.RingTheory.Localization.IdealIffMapEqBotAway
import Mathlib.AlgebraicGeometry.Cover.Open
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Translation
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealLocallyIsoOverUnitIffMapEqBot

public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Equations for the locus of fibrewise triviality

Test an open by all arrows over it. In this formulation functoriality follows
by composition and locality follows by lifting along the covering maps.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityIdeal

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct


namespace P2mSeesawAffineRep

section Tests

variable {X T : Scheme.{u}}

/-- The module is locally isomorphic over the base to the unit module. -/
abbrev LIO (q : X ⟶ T) (M : X.Modules) : Prop :=
  Scheme.Modules.LocallyIsoOver q M (SheafOfModules.unit X.ringCatSheaf)

theorem lio_of_iso {q : X ⟶ T} {M M' : X.Modules} (e : M ≅ M') (h : LIO q M) : LIO q M' :=
  (Scheme.Modules.LocallyIsoOver.of_iso q e.symm).trans h

private theorem arrows (q : X ⟶ T) (M : X.Modules) :
    LIO q M ↔ ∀ x : T, ∃ U : T.Opens, x ∈ U ∧
      ∀ (Y : Scheme.{u}) (a : Y ⟶ X), (∀ y : Y, q (a y) ∈ U) →
        Nonempty ((Scheme.Modules.pullback a).obj M ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  constructor
  · intro h x
    obtain ⟨U, hx, ⟨frame⟩⟩ := h x
    refine ⟨U, hx, fun Y a ha => ?_⟩
    let j := (q ⁻¹ᵁ U).ι
    have sub : Set.range a ⊆ Set.range j := by
      unfold j
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact ha y
    let b := IsOpenImmersion.lift j a sub
    exact ⟨Scheme.Modules.pullbackAlongFactorizationIso a b j
      (IsOpenImmersion.lift_fac _ _ _) M ≪≫
      (Scheme.Modules.pullback b).mapIso (frame ≪≫ Scheme.Modules.pullbackUnitIso j) ≪≫
      Scheme.Modules.pullbackUnitIso b⟩
  · intro h x
    obtain ⟨U, hx, trivialOn⟩ := h x
    obtain ⟨e⟩ := trivialOn _ (q ⁻¹ᵁ U).ι (fun y => y.property)
    exact ⟨U, hx, ⟨e ≪≫ (Scheme.Modules.pullbackUnitIso _).symm⟩⟩

theorem lio_precomp {Y : Scheme.{u}} (q : X ⟶ T) (g : Y ⟶ X) (M : X.Modules)
    (h : LIO q M) : LIO (g ≫ q) ((Scheme.Modules.pullback g).obj M) := by
  apply (arrows _ _).mpr
  intro x
  obtain ⟨U, hx, frame⟩ := (arrows _ _).mp h x
  refine ⟨U, hx, fun Z a ha => ?_⟩
  obtain ⟨e⟩ := frame Z (a ≫ g) (by simpa only [Scheme.Hom.comp_apply] using ha)
  exact ⟨(Scheme.Modules.pullbackComp a g).app M ≪≫ e⟩

variable (p : X ⟶ T) (N : X.Modules) {B : Scheme.{u}}

/-- Local triviality over the new base after pullback along ψ. -/
abbrev F (ψ : B ⟶ T) : Prop :=
  LIO (Limits.pullback.snd p ψ) ((Scheme.Modules.pullback (Limits.pullback.fst p ψ)).obj N)

theorem squares (ψ : B ⟶ T) :
    F p N ψ ↔ ∀ x : B, ∃ U : B.Opens, x ∈ U ∧
      ∀ (Y : Scheme.{u}) (a : Y ⟶ X) (b : Y ⟶ B), a ≫ p = b ≫ ψ → (∀ y : Y, b y ∈ U) →
        Nonempty ((Scheme.Modules.pullback a).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  unfold F
  rw [arrows]
  constructor
  · intro h x
    obtain ⟨U, hx, frame⟩ := h x
    refine ⟨U, hx, fun Y a b comm hb => ?_⟩
    obtain ⟨e⟩ := frame Y (Limits.pullback.lift a b comm) (fun y => by
      rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_snd]
      exact hb y)
    exact ⟨Scheme.Modules.pullbackAlongFactorizationIso a _ _
      (Limits.pullback.lift_fst a b comm) N ≪≫ e⟩
  · intro h x
    obtain ⟨U, hx, frame⟩ := h x
    refine ⟨U, hx, fun Y f hf => ?_⟩
    obtain ⟨e⟩ := frame Y (f ≫ Limits.pullback.fst p ψ) (f ≫ Limits.pullback.snd p ψ)
      (by rw [Category.assoc, Limits.pullback.condition, Category.assoc])
      (fun y => by rw [Scheme.Hom.comp_apply]; exact hf y)
    exact ⟨(Scheme.Modules.pullbackComp _ _).app N ≪≫ e⟩

theorem F_comp {C : Scheme.{u}} (ψ : B ⟶ T) (z : C ⟶ B) (h : F p N ψ) : F p N (z ≫ ψ) := by
  apply (squares _ _ _).mpr
  intro x
  obtain ⟨U, hx, frame⟩ := (squares _ _ _).mp h (z x)
  refine ⟨z ⁻¹ᵁ U, hx, fun Y a b comm hb => frame Y a (b ≫ z) ?_ ?_⟩
  · rw [Category.assoc, comm]
  · intro y
    rw [Scheme.Hom.comp_apply]
    exact hb y

theorem F_of_openCover (ψ : B ⟶ T) (C : B.OpenCover)
    (h : ∀ i, F p N (C.f i ≫ ψ)) : F p N ψ := by
  apply (squares _ _ _).mpr
  intro x
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  obtain ⟨V, hy, frame⟩ := (squares _ _ _).mp (h i) y
  refine ⟨C.f i ''ᵁ V, ⟨y, hy, rfl⟩, fun Y a b comm hb => ?_⟩
  have sub : Set.range b ⊆ Set.range (C.f i) := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, _, eq⟩ := hb w
    exact ⟨v, eq⟩
  let d := IsOpenImmersion.lift (C.f i) b sub
  have fac : d ≫ C.f i = b := IsOpenImmersion.lift_fac _ _ _
  apply frame Y a d (by rw [← Category.assoc, fac, comm])
  intro w
  obtain ⟨v, hv, eq⟩ := hb w
  have same : d w = v := (C.f i).isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, fac]
    exact eq.symm)
  exact same.symm ▸ hv

end Tests

theorem glueLift {Y Z T : Scheme.{u}} (iota : Z ⟶ T) [Mono iota] (ψ : Y ⟶ T)
    (C : Y.OpenCover) (localLift : ∀ i, ∃ l : C.X i ⟶ Z, l ≫ iota = C.f i ≫ ψ) :
    ∃ l : Y ⟶ Z, l ≫ iota = ψ := by
  classical
  choose l fac using localLift
  have agree (i j : C.I₀) :
      Limits.pullback.fst (C.f i) (C.f j) ≫ l i = Limits.pullback.snd (C.f i) (C.f j) ≫ l j := by
    apply (cancel_mono iota).mp
    rw [Category.assoc, Category.assoc, fac, fac, ← Category.assoc, Limits.pullback.condition,
      Category.assoc]
  refine ⟨C.glueMorphisms l agree, ?_⟩
  apply C.hom_ext
  intro i
  rw [← Category.assoc, C.ι_glueMorphisms, fac]


section Equations

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N : X.Modules)

theorem represent
    (loc : ∀ x : PrimeSpectrum A, ∃ (s : A) (J : Ideal A), s ∉ x.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B s) →
        (F c N (Spec.map (CommRingCat.ofHom (algebraMap A B))) ↔ J.map (algebraMap A B) = ⊥)) :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] (f : A →+* B),
      F c N (Spec.map (CommRingCat.ofHom f)) ↔ I.map f = ⊥ := by
  classical
  choose s J avoids test using loc
  have span : Ideal.span (Set.range s) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
      (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, avoids x⟩)
  let a (x : PrimeSpectrum A) := algebraMap A (Localization.Away (s x))
  refine Ideal.exists_forall_iff_map_eq_bot_of_forall_away A
    (fun B _ f => F c N (Spec.map (CommRingCat.ofHom f))) ?_ ?_ _ s span
    (fun x => (J x).map (a x)) ?_
  · intro B C _ _ g f h
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact F_comp c N _ _ h
  · intro B _ f κ r hr cover
    apply F_of_openCover c N _
      (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of B) r hr).openCover
    intro i
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using! cover i
  · intro x B _ g
    let : Algebra A B := (g.comp (a x)).toAlgebra
    rw [Ideal.map_map]
    exact test x B
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (s x)) (s x)).map g)

theorem factor (I : Ideal A)
    (test : ∀ (B : Type u) [CommRing B] (f : A →+* B),
      F c N (Spec.map (CommRingCat.ofHom f)) ↔ I.map f = ⊥)
    {Y : Scheme.{u}} (ψ : Y ⟶ Spec (.of A)) :
    (∃ l : Y ⟶ Spec (.of (A ⧸ I)), l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = ψ) ↔
      F c N ψ := by
  constructor
  · rintro ⟨l, rfl⟩
    exact F_comp c N _ l ((test _ _).mpr (by rw [Ideal.map_quotient_self]))
  · intro h
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    apply glueLift _ ψ Y.affineCover
    intro i
    obtain ⟨f, eq⟩ := Spec.map_surjective (Y.affineCover.f i ≫ ψ)
    have holds := F_comp c N ψ (Y.affineCover.f i) h
    erw [← eq] at holds
    have ker := (Ideal.map_eq_bot_iff_le_ker _).mp ((test _ f.hom).mp holds)
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I f.hom (fun a ha => ker ha))), ?_⟩
    erw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
    exact eq

end Equations

end P2mSeesawAffineRep

end

end AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityIdeal

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

universe u

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityIdeal.P2mSeesawAffineRep in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A
        B)))).appTop)
    (N Ninv : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hNinv : Scheme.Modules.IsInvertible
      Ninv)
    (hfib : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠
            0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj Ninv, ⊤), t
            ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A
            K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj Ninv ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ I : Ideal A, ∀ {T' : Scheme.{u}} (ψ : T' ⟶ Spec (CommRingCat.of A)),
      (∃ z : T' ⟶ Spec (CommRingCat.of (A ⧸ I)), z ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸
        I))) = ψ) ↔
        Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c ψ)
          ((Scheme.Modules.pullback (Limits.pullback.fst c ψ)).obj N)
          (SheafOfModules.unit (Limits.pullback c ψ).ringCatSheaf) :=
  by
    obtain ⟨I, test⟩ := represent c N
      (exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot c hH0 N Ninv hN hNinv hfib hinv)
    exact ⟨I, fun ψ => factor c N I test ψ⟩
end AlgebraicGeometry.Scheme.Modules.IsInvertible
end ProofImplementation
