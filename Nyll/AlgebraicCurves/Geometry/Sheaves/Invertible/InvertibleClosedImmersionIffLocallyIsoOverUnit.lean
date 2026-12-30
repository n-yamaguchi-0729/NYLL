/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Translation
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIffLocallyIsoOverUnit

import StacksFrontier.AlgebraicGeometry.Descent.ClosedSubschemeLocalRepresentatives

/-! # Descent of the triviality locus from affine charts -/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityClosedLocus

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover


namespace P2mSeesawGeneralBase

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityIdeal.P2mSeesawAffineRep

open Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
open P2mSeesawLocalRep (isIso_unit_of_isIso)

section Iteration

variable {X T B C : Scheme.{u}} (p : X ⟶ T) (i : B ⟶ T) (b : C ⟶ B)

private theorem sections
    (h : Function.Bijective (Limits.pullback.snd p (b ≫ i)).appTop) :
    Function.Bijective (Limits.pullback.snd (Limits.pullback.snd p i) b).appTop := by
  rw [← pullbackLeftPullbackSndIso_hom_snd p i b, Scheme.Hom.comp_appTop]
  have : IsIso (pullbackLeftPullbackSndIso p i b).hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (pullbackLeftPullbackSndIso p i b).hom.op))
  exact (ConcreteCategory.bijective_of_isIso (pullbackLeftPullbackSndIso p i b).hom.appTop).comp h

private def compare (M : X.Modules) :
    (Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd p i) b)).obj
      ((Scheme.Modules.pullback (Limits.pullback.fst p i)).obj M) ≅
    (Scheme.Modules.pullback (pullbackLeftPullbackSndIso p i b).hom).obj
      ((Scheme.Modules.pullback (Limits.pullback.fst p (b ≫ i))).obj M) :=
  (Scheme.Modules.pullbackComp _ _).app M ≪≫
    Scheme.Modules.pullbackAlongFactorizationIso _ _ _
      (pullbackLeftPullbackSndIso_hom_fst p i b) M

private theorem descendSection {Y Z : Scheme.{u}} (e : Y ≅ Z) {M : Y.Modules} {L : Z.Modules}
    (a : M ≅ (Scheme.Modules.pullback e.hom).obj L) (h : ∃ x : Γ(M, ⊤), x ≠ 0) :
    ∃ x : Γ(L, ⊤), x ≠ 0 := by
  have := isIso_unit_of_isIso e
  let u := (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app L
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, eq⟩ := (ConcreteCategory.bijective_of_isIso (u.app ⊤)).surjective (a.hom.app ⊤ x)
  refine ⟨y, fun hy => hx ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (a.hom.app ⊤)).injective
  rw [← eq, hy, map_zero, map_zero]
  rfl

private theorem iterate (M : X.Modules) :
    F p M (b ≫ i) ↔ F (Limits.pullback.snd p i)
      ((Scheme.Modules.pullback (Limits.pullback.fst p i)).obj M) b := by
  let e := pullbackLeftPullbackSndIso p i b
  have projection : e.hom ≫ Limits.pullback.snd p (b ≫ i) =
      Limits.pullback.snd (Limits.pullback.snd p i) b := pullbackLeftPullbackSndIso_hom_snd p i b
  constructor
  · intro h
    have k := lio_precomp _ e.hom _ h
    rw [projection] at k
    exact lio_of_iso (compare p i b M).symm k
  · intro h
    have k := lio_precomp _ e.inv _ (lio_of_iso (compare p i b M) h)
    rw [← projection, Iso.inv_hom_id_assoc] at k
    exact lio_of_iso ((Scheme.Modules.pullbackAlongFactorizationIso _ _ _
      e.inv_hom_id _).symm ≪≫ (Scheme.Modules.pullbackId _).app _) k

end Iteration

section KI

variable {R : Type u} [CommRing R] {X T : Scheme.{u}} (c : X ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
  (N Ninv : (Limits.pullback c t).Modules)

/-- The local ideal condition on an affine open. -/
def KI (U : T.affineOpens) (I : Ideal Γ(T, U)) : Prop :=
  ∀ ⦃T' : Scheme.{u}⦄ (ψ' : T' ⟶ Spec (.of Γ(T, U))),
    F (Limits.pullback.snd c t) N (ψ' ≫ U.property.fromSpec) ↔
      ∃ z : T' ⟶ Spec (.of (Γ(T, U) ⧸ I)),
        z ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = ψ'

variable [IsLocallyNoetherian T] [IsProper c] [Flat c]
variable (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
  Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
variable (hN : Scheme.Modules.IsInvertible N) (hNinv : Scheme.Modules.IsInvertible Ninv)
variable (hfib : ∀ (K : Type u) [Field K] (k : Spec (.of K) ⟶ T),
  (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s
    ≠ 0) →
  (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj Ninv,
    ⊤), s' ≠ 0) →
    Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N ≅
      SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf))
variable (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
  Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
    Nonempty ((Scheme.Modules.pullback g).obj Ninv ≅ SheafOfModules.unit Y.ringCatSheaf))
include hH0 hN hNinv hfib hinv

theorem exists_KI (U : T.affineOpens) : ∃ I : Ideal Γ(T, U), KI c t N U I := by
  have : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian U
  let p := Limits.pullback.snd c t
  let i := U.property.fromSpec
  let j := Limits.pullback.fst p i
  obtain ⟨I, test⟩ :=
    Scheme.Modules.IsInvertible.exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
      (Limits.pullback.snd p i) (by
        intro B _ _
        apply sections
        apply sections
        obtain ⟨f, eq⟩ := Spec.map_surjective
          ((Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) B)) ≫ i) ≫ t)
        rw [← eq]
        let : Algebra R B := f.hom.toAlgebra
        exact hH0 B)
      _ _ (hN.pullback j) (hNinv.pullback j) (by
        intro K _ _ h h'
        let b := Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) K))
        let e := pullbackLeftPullbackSndIso p i b
        obtain ⟨frame⟩ := hfib K (b ≫ i)
          (descendSection e (compare p i b N) h) (descendSection e (compare p i b Ninv) h')
        exact ⟨compare p i b N ≪≫ (Scheme.Modules.pullback e.hom).mapIso frame ≪≫
          Scheme.Modules.pullbackUnitIso _⟩) (by
        intro Y g h
        let pull (M : (Limits.pullback c t).Modules) := (Scheme.Modules.pullbackComp g j).app M
        exact (hinv Y (g ≫ j) (h.map fun a => (pull N).symm ≪≫ a)).map
          fun a => pull Ninv ≪≫ a)
  exact ⟨I, fun {_} b => (iterate p i b N).trans (test b).symm⟩

end KI

universe v

/-- Extend the Stacks comparison of closed representatives to a global
factorization criterion when the predicate is local on the source. -/
theorem _root_.AlgebraicGeometry.Scheme.closedRepresentative {T : Scheme.{u}}
    (P : ∀ {Y : Scheme.{u}}, (Y ⟶ T) → Prop)
    (base : ∀ {Y B : Scheme.{u}} (g : Y ⟶ T) (v : B ⟶ Y), P g → P (v ≫ g))
    (cover : ∀ {Y : Scheme.{u}} (g : Y ⟶ T) (C : Scheme.OpenCover.{v} Y),
      (∀ i, P (C.f i ≫ g)) → P g)
    (charts : Scheme.OpenCover.{v} T) (W : ∀ i, Over (charts.X i))
    [∀ i, IsClosedImmersion (W i).hom]
    (represents : ∀ i, ∀ {B : Scheme.{u}} (k : B ⟶ charts.X i),
      P (k ≫ charts.f i) ↔ ∃ z : B ⟶ (W i).left, z ≫ (W i).hom = k) :
    ∃ Z : Over T, IsClosedImmersion Z.hom ∧
      (∀ {Y : Scheme.{u}} (g : Y ⟶ T), (∃ z : Y ⟶ Z.left, z ≫ Z.hom = g) ↔ P g) ∧
      ∀ i, Nonempty ((Over.pullback (charts.f i)).obj Z ≅ W i) := by
  classical
  let Q : Over T → Prop := fun A => P A.hom
  have stable : ClosedSubschemeDescent.IsStableUnderPullback Q := by
    intro A B m h
    change P A.hom
    rw [← Over.w m]
    exact base _ _ h
  have test (i : charts.I₀) (A : Over (charts.X i)) :
      Q ((Over.map (charts.f i)).obj A) ↔ Nonempty (A ⟶ W i) := by
    refine (represents i A.hom).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨Over.homMk g hg⟩
    · rintro ⟨g⟩
      exact ⟨g.left, Over.w g⟩
  obtain ⟨Z, hZ, comparison⟩ :=
    ClosedSubschemeDescent.exists_isClosedImmersion_of_localRepresentatives charts.f W
      (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ charts.mem₀) stable test
  let iso (i : charts.I₀) := Classical.choice (comparison i)
  have universal : P Z.hom := by
    apply cover _ (charts.pullback₁ Z.hom)
    intro i
    change P (Limits.pullback.fst Z.hom (charts.f i) ≫ Z.hom)
    rw [Limits.pullback.condition]
    exact (test i ((Over.pullback (charts.f i)).obj Z)).mpr ⟨(iso i).hom⟩
  refine ⟨Z, hZ, fun {Y} ψ => ⟨?_, ?_⟩, comparison⟩
  · rintro ⟨z, rfl⟩
    exact base _ z universal
  · intro h
    let C := charts.pullback₁ ψ
    have localLift (i : charts.I₀) : ∃ l : C.X i ⟶ Z.left, l ≫ Z.hom = C.f i ≫ ψ := by
      let A := Over.mk (Limits.pullback.snd ψ (charts.f i))
      have ha : Q ((Over.map (charts.f i)).obj A) := by
        change P (Limits.pullback.snd ψ (charts.f i) ≫ charts.f i)
        rw [← Limits.pullback.condition]
        exact base _ _ h
      obtain ⟨l⟩ := (test i A).mp ha
      let g := l ≫ (iso i).inv
      refine ⟨g.left ≫ Limits.pullback.fst Z.hom (charts.f i), ?_⟩
      have fac : g.left ≫ Limits.pullback.snd Z.hom (charts.f i) =
          Limits.pullback.snd ψ (charts.f i) := Over.w g
      change _ = Limits.pullback.fst ψ (charts.f i) ≫ ψ
      erw [Category.assoc, Limits.pullback.condition, ← Category.assoc, fac,
        ← Limits.pullback.condition]
    exact glueLift Z.hom ψ C localLift

section Main

variable {R : Type u} [CommRing R] {X T : Scheme.{u}} (c : X ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
  (N : (Limits.pullback c t).Modules)

theorem exists_isClosedImmersion (hex : ∀ U : T.affineOpens, ∃ I : Ideal Γ(T, U), KI c t N U I) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T), (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔ F (Limits.pullback.snd c t) N ψ
        := by
  classical
  choose I represents using hex
  let charts : T.OpenCover :=
    ⟨⟨T.affineOpens, fun U => Spec (.of Γ(T, U)), fun U => U.property.fromSpec⟩,
      (Scheme.presieve₀_mem_precoverage_iff _).mpr ⟨fun x => by
        obtain ⟨U, aff, hx, _⟩ :=
          exists_isAffineOpen_mem_and_subset (X := T) (x := x) (U := ⊤) trivial
        refine ⟨⟨U, aff⟩, ?_⟩
        change x ∈ aff.fromSpec.opensRange
        rwa [aff.opensRange_fromSpec], fun U =>
          IsAffineOpen.isOpenImmersion_fromSpec (U : T.affineOpens).property⟩⟩
  let W (i : charts.I₀) : Over (charts.X i) :=
    Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))))
  have closed (i : charts.I₀) : IsClosedImmersion (W i).hom :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))
      Ideal.Quotient.mk_surjective
  obtain ⟨Z, hZ, test, -⟩ :=
    Scheme.closedRepresentative (fun {_} g => F (Limits.pullback.snd c t) N g)
    (fun g v => F_comp _ _ g v) (fun g C => F_of_openCover _ _ g C) charts W
    (fun i {_} k => represents i k)
  exact ⟨Z.left, Z.hom, hZ, fun ψ => test ψ⟩

end Main

end P2mSeesawGeneralBase

end

end AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityClosedLocus

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

universe u

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs.InvertibleTrivialityClosedLocus in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R)) [IsProper c] [Flat
      c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R
        B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (N Ninv : (Limits.pullback c t).Modules)
    (hN : Scheme.Modules.IsInvertible N) (hNinv : Scheme.Modules.IsInvertible Ninv)
    (hfib : ∀ (K : Type u) [Field K] (k : Spec (CommRingCat.of K) ⟶ T),
      (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N,
        ⊤), s ≠ 0) →
      (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj
        Ninv, ⊤), s' ≠ 0) →
        Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N
          ≅
          SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj Ninv ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj N)
            (SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) ψ).ringCatSheaf) :=
  P2mSeesawGeneralBase.exists_isClosedImmersion c t N
    (P2mSeesawGeneralBase.exists_KI c t N Ninv hH0 hN hNinv hfib hinv)
end AlgebraicGeometry.Scheme.Modules.IsInvertible
end ProofImplementation
