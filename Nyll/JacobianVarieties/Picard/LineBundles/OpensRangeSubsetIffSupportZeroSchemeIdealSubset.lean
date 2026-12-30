/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverPreimage
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardFibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackMapCounitAppNeZero
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleZeroSchemeIdealEq
public import StacksFrontier.AlgebraicGeometry.ModulePullbackPseudofunctor.Basic

import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.IsIsoBaseChangeHomPushforward
import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

/-!
# Fibrewise support of the unique section

Pass to an open trivializing the direct image. Cohomology and base change
identifies that trivialization with a generator of the restricted direct
image. Evaluation gives a section on this chart. The bad locus is the
proper image of its zeros outside the specified open.
-/

@[expose] public section

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

universe u

namespace JacobianVarieties.Picard.Proofs.ZeroSupportOpen.AlgebraicGeometry.RelPicard.FinTransport

scoped instance full_pullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pullback f).Full := by
  exact (Stacks.RingedSpace.modulePullbackEquivalence f.toLRSHom.toShHom).full_functor

scoped instance faithful_pullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pullback f).Faithful := by
  exact (Stacks.RingedSpace.modulePullbackEquivalence f.toLRSHom.toShHom).faithful_functor

/-- Every nonzero section on the fibre has its zeros in the prescribed open. -/
abbrev FinerAt {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (U : C.Opens)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : (pullback c t).Modules)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T) : Prop :=
  ∀ σ : 𝟙_ (pullback c (s ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c s rfl)).obj M,
    σ ≠ 0 → ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (s ≫ t))) ⊆
      ((pullback.fst c (s ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (s ≫ t)))

/-- Transport the fibre support condition through base change and a module comparison. -/
theorem finerAt_transport {R : Type u} [CommRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    (U : C.Opens) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec
      (CommRingCat.of R))
    (ψ : SchemeHomOver t' t) (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (M' : (pullback c t').Modules) (i : M' ≅ (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj M)
    {k : Type u} [Field k] (x' : Spec (CommRingCat.of k) ⟶ T') :
    FinerAt c U t' M' x' ↔ FinerAt c U t M (x' ≫ ψ.val) := by
  have eq : x' ≫ t' = (x' ≫ ψ.val) ≫ t := by rw [Category.assoc, ψ.property]
  let d : pullback c (x' ≫ t') ≅ pullback c ((x' ≫ ψ.val) ≫ t) := pullback.congrHom rfl eq
  let a := mapOnProdOver c x' (g' := t') rfl
  let b := mapOnProdOver c (x' ≫ ψ.val) (g' := t) rfl
  have projEq : d.hom ≫ pullback.fst c ((x' ≫ ψ.val) ≫ t) = pullback.fst c (x' ≫ t') := by
    unfold d
    rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
  have comm : a ≫ baseChangeSnd c ψ = d.hom ≫ b := by
    apply pullback.hom_ext
    · unfold a b
      rw [Category.assoc, baseChangeSnd_over_curve, Category.assoc, mapOnProdOver_fst,
        mapOnProdOver_fst, projEq]
    · simp only [a, b, d, Category.assoc, (isPullback_baseChangeSnd c ψ).w,
        mapOnProdOver_snd, mapOnProdOver_snd_assoc, pullback.congrHom_hom,
        pullback.lift_snd_assoc, Category.id_comp]
  let j := (Scheme.Modules.pullback a).mapIso i ≪≫
    Stacks.Cech.pullbackSquareIso _ _ _ _ comm M
  have bounds : d.hom.base ⁻¹' ((pullback.fst c ((x' ≫ ψ.val) ≫ t)) ⁻¹' (U : Set C)) =
      (pullback.fst c (x' ≫ t')) ⁻¹' (U : Set C) := by
    rw [← projEq]
    rfl
  have invariant := Scheme.Modules.forall_zeroSchemeSupport_subset_iff_of_isIso d.hom
    (hM.pullback b) j ((pullback.fst c ((x' ≫ ψ.val) ≫ t)) ⁻¹' (U : Set C))
  rw [bounds] at invariant
  exact invariant

end JacobianVarieties.Picard.Proofs.ZeroSupportOpen.AlgebraicGeometry.RelPicard.FinTransport

open JacobianVarieties.Picard.Proofs.ZeroSupportOpen.AlgebraicGeometry.RelPicard.FinTransport

namespace AlgebraicGeometry.RelPicard

private theorem sameZeros {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k))
    (V : Y.TwoAffineOpenCover) {M : Y.Modules} (line : Scheme.Modules.IsInvertible M)
    (dim : Module.finrank k (V.sectionsOf q M).H0 = 1)
    {a b : 𝟙_ Y.Modules ⟶ M} (ha : a ≠ 0) (hb : b ≠ 0) :
    Scheme.Modules.zeroSchemeIdeal a = Scheme.Modules.zeroSchemeIdeal b := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom q ⊤
  let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom q M ⊤
  let E := (Scheme.Modules.unitHomEquivTop M).symm
  have zero : E 0 = 0 := by
    change (Scheme.Modules.Hom.app (0 : 𝟙_ Y.Modules ⟶ M) ⊤) (1 : Γ(Y, ⊤)) = 0
    rw [Scheme.Modules.Hom.zero_app]
    rfl
  obtain ⟨e, _⟩ := V.exists_linearEquiv_sectionsOf_H0 q M
  have ne : E a ≠ 0 := fun h => ha (E.injective (h.trans zero.symm))
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ ne).mp
    (e.finrank_eq.trans dim) (E b)
  have unit : IsUnit r := IsUnit.mk0 r fun h => hb (E.injective
    (hr.symm.trans (by rw [h, zero_smul]; exact zero.symm)))
  exact line.zeroSchemeIdeal_eq_of_app_eq_smul a b _ (unit.map (algebraMap k Γ(Y, ⊤))) hr.symm

private theorem supportOpen {R : Type u} [CommRing R] {C T : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsProper c] (U : C.Opens) (t : T ⟶ Spec (.of R))
    {M : (pullback c t).Modules} (line : Scheme.Modules.IsInvertible M)
    (a : 𝟙_ (pullback c t).Modules ⟶ M)
    (unique : ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T),
      Scheme.Modules.pullbackUnitHom (mapOnProdOver c s (g' := t) rfl) a ≠ 0 ∧
      ∀ b : 𝟙_ _ ⟶ (Scheme.Modules.pullback (mapOnProdOver c s (g' := t) rfl)).obj M,
        b ≠ 0 → Scheme.Modules.zeroSchemeIdeal b =
          Scheme.Modules.zeroSchemeIdeal
            (Scheme.Modules.pullbackUnitHom (mapOnProdOver c s rfl) a)) :
    ∃ W : T.Opens, ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T),
      Set.range s ⊆ (W : Set T) ↔ FinerAt c U t M s := by
  let Z := (Scheme.Modules.zeroSchemeIdeal a).support
  let bad := (Z : Set _) ∩ ((pullback.fst c t) ⁻¹' (U : Set C))ᶜ
  have closed := (pullback.snd c t).isClosedMap bad
    (Z.isClosed.inter ((pullback.fst c t) ⁻¹ᵁ U).isOpen.isClosed_compl)
  refine ⟨⟨_, closed.isOpen_compl⟩, ?_⟩
  intro k _ s
  let m := mapOnProdOver c s (g' := t) rfl
  have square := isPullback_mapOnProdOver c s (g' := t) rfl
  obtain ⟨ne, agree⟩ := unique k s
  have first (z : ↥(pullback c (s ≫ t))) :
      pullback.fst c t (m z) = pullback.fst c (s ≫ t) z := by
    rw [← Scheme.Hom.comp_apply, mapOnProdOver_fst]
  constructor
  · intro h b hb
    rw [agree b hb, line.support_zeroSchemeIdeal_pullback]
    intro z hz
    by_contra outside
    have image : (pullback.snd c t) (m z) ∈ Set.range s := by
      rw [← Scheme.Hom.comp_apply, square.w]
      exact ⟨_, rfl⟩
    refine h image ⟨m z, ⟨hz, ?_⟩, rfl⟩
    change pullback.fst c t (m z) ∉ U
    rw [first]
    exact outside
  · intro h y hy
    rintro ⟨z, ⟨hz, outside⟩, rfl⟩
    obtain ⟨w, hw⟩ : z ∈ Set.range (pullback.fst (pullback.snd c t) s) := by
      rw [Scheme.Pullback.range_fst]
      exact hy
    have lift : m (square.isoPullback.inv w) = z := by
      rw [← Scheme.Hom.comp_apply, square.isoPullback_inv_fst, hw]
    have bound := h _ ne
    rw [line.support_zeroSchemeIdeal_pullback] at bound
    apply outside
    change pullback.fst c t z ∈ U
    rw [← lift, first]
    refine bound (show square.isoPullback.inv w ∈ m.base ⁻¹' (Z : Set _) from ?_)
    change m (square.isoPullback.inv w) ∈ Z
    rwa [lift]

private theorem glueSupport {T : Scheme.{u}}
    (P : ∀ {k : Type u} [Field k], (Spec (.of k) ⟶ T) → Prop)
    (W : T → T.Opens) (cover : ∀ p, p ∈ W p)
    (test : ∀ p, ∃ A : (W p : Scheme.{u}).Opens, ∀ (k : Type u) [Field k]
      (s : Spec (.of k) ⟶ (W p : Scheme.{u})), Set.range s ⊆ (A : Set _) ↔ P (s ≫ (W p).ι)) :
    ∃ O : T.Opens, ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T),
      Set.range s ⊆ (O : Set _) ↔ P s := by
  choose A spec using test
  refine ⟨⨆ p, (W p).ι ''ᵁ A p, ?_⟩
  intro k _ s
  let z : Spec (.of k) := IsLocalRing.closedPoint k
  have lift (p : T) (h : s z ∈ W p) :
      ∃ g : Spec (.of k) ⟶ (W p : Scheme.{u}), g ≫ (W p).ι = s := by
    have range : Set.range s ⊆ Set.range (W p).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      rwa [Subsingleton.elim w z]
    exact ⟨_, IsOpenImmersion.lift_fac (W p).ι s range⟩
  constructor
  · intro h
    obtain ⟨p, y, hy, eq⟩ := TopologicalSpace.Opens.mem_iSup.mp (h ⟨z, rfl⟩)
    obtain ⟨g, fact⟩ := lift p (by rw [← eq]; exact y.property)
    rw [← fact] at eq ⊢
    apply (spec p k g).mp
    rintro _ ⟨w, rfl⟩
    have same : y = g z := (W p).ι.isOpenEmbedding.injective
      (eq.trans (Scheme.Hom.comp_apply g (W p).ι z))
    rwa [Subsingleton.elim w z, ← same]
  · intro h
    obtain ⟨g, hg⟩ := lift (s z) (cover _)
    have seen := (spec (s z) k g).mpr (by rw [hg]; exact h)
    rintro _ ⟨w, rfl⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s z, g w, seen ⟨w, rfl⟩,
      (Scheme.Hom.comp_apply g (W (s z)).ι w).symm.trans
        (congrArg (fun f : Spec (.of k) ⟶ T => f w) hg)⟩

theorem exists_opens_range_subset_iff_forall_support_zeroSchemeIdeal_subset_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover) (U : C.Opens)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1) :
    ∃ U' : T.Opens, ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      Set.range ⇑s ⊆ (U' : Set T) ↔
        ∀ σ : 𝟙_ (pullback c (s ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c s
          rfl)).obj M,
          σ ≠ 0 → ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (s ≫ t))) ⊆
            ((pullback.fst c (s ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (s ≫ t))) := by
  have line := (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp
    (isLocallyFreeOfRank_pushforward_of_forall_fibre_of_twoAffineOpenCover R c 𝒱 t M hM 1 hfib)
  choose W cover trivialization using line.exists_trivialization
  refine glueSupport (fun {_} _ s => FinerAt c U t M s) W cover ?_
  intro p
  let v := (W p).ι ≫ t
  let ψ : SchemeHomOver v t := ⟨(W p).ι, rfl⟩
  let N := (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj M
  let q := pullback.snd c v
  have hn : Scheme.Modules.IsInvertible N := hM.pullback _
  have ranks : ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ (W p : Scheme.{u}))
      (V : (pullback q s).TwoAffineOpenCover),
      Subsingleton (V.sectionsOf (fibreAt c v s) (fibreModule c v s N)).H1 ∧
      Module.finrank k (V.sectionsOf (fibreAt c v s) (fibreModule c v s N)).H0 = 1 := by
    intro k _ s V
    let f := pullback.fst q s
    have sq := (IsPullback.of_hasPullback q s).paste_horiz (isPullback_baseChangeSnd c ψ)
    obtain ⟨D, ⟨a⟩, ⟨b⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
      c t M (s ≫ ψ.val) (fibreAt c v s) (f ≫ baseChangeSnd c ψ) sq (fibreModule c v s N)
      ((Scheme.Modules.pullbackComp f (baseChangeSnd c ψ)).app M) V
    obtain ⟨vanish, rank⟩ := hfib k (s ≫ ψ.val) D
    exact ⟨b.toEquiv.subsingleton, a.finrank_eq.trans rank⟩
  have := baseChangeIsoOfFibreH1 R c 𝒱 ψ M hM fun k _ s V => (hfib k s V).1
  let frame : 𝟙_ (W p : Scheme.{u}).Modules ≅ (Scheme.Modules.pushforward q).obj N :=
    (trivialization p).some.symm ≪≫ asIso ((baseChangeNatTrans
      (BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ))).app M)
  let gen := (Scheme.Modules.pullbackUnitIso q).symm ≪≫ (Scheme.Modules.pullback q).mapIso frame
  let a := gen.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction q).counit.app N
  suffices localOpen : ∃ O : (W p : Scheme.{u}).Opens, ∀ (k : Type u) [Field k]
      (s : Spec (.of k) ⟶ (W p : Scheme.{u})), Set.range s ⊆ (O : Set _) ↔ FinerAt c U v N s by
    obtain ⟨O, spec⟩ := localOpen
    exact ⟨O, fun k _ s => (spec k s).trans
      (finerAt_transport c U t v ψ M hM N (Iso.refl _) s)⟩
  apply supportOpen c U v hn a
  intro k _ s
  let m := mapOnProdOver c s (g' := v) rfl
  have ne : Scheme.Modules.pullbackUnitHom m a ≠ 0 := by
    intro h
    unfold a at h
    erw [Scheme.Modules.pullbackUnitHom_def, CategoryTheory.Functor.map_comp,
      Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_left_eq_zero] at h
    exact pullback_map_counit_app_ne_zero_of_forall_fibre_of_twoAffineOpenCover
      R c 𝒱 v N hn ranks s h
  refine ⟨ne, ?_⟩
  intro b hb
  have : IsAffineHom (pullback.fst c (s ≫ v)) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback c (s ≫ v)).flip
      inferInstance
  let A := 𝒱.preimage (pullback.fst c (s ≫ v))
  obtain ⟨B, ⟨e⟩, _⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c v N s (pullback.snd c (s ≫ v)) m (isPullback_mapOnProdOver c s rfl)
    ((Scheme.Modules.pullback m).obj N) (Iso.refl _) A
  exact sameZeros (pullback.snd c (s ≫ v)) A (hn.pullback m)
    (e.finrank_eq.trans (ranks k s B).2) hb ne

end AlgebraicGeometry.RelPicard
