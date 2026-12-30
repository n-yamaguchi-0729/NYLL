/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeIsoPullbackIso
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBasePullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseIffIso
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseFacesPullbackCubeIff
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Triviality of the rigidified pullback along a small extension -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-- Triviality on a face can be tested after any substitution over a local ring. -/
theorem localFace {S B : Type} [CommRing S] [CommRing B] [IsLocalRing B]
    {X Y Z W : Scheme.{0}} {x : X ⟶ Spec (.of B)} {y : Y ⟶ Spec (.of S)}
    (σ : Spec (.of B) ⟶ Spec (.of S)) (θ : X ⟶ Y) (w : θ ≫ y = x ≫ σ)
    {M : W.Modules} {face : Y ⟶ W}
    (test : LocIsoOnBase y ((Scheme.Modules.pullback face).obj M) (𝟙_ _))
    (i : X ⟶ Z) (d : Z ⟶ W) (eq : i ≫ d = θ ≫ face) :
    Nonempty ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback d).obj M) ≅ 𝟙_ _) := by
  have h := LocIsoOnBase.pullback_of_comp_eq x θ σ w test
  obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_isLocalRing _ _ _).mp h
  exact ⟨(Stacks.Modules.pullbackSquareIso face i d θ eq.symm).app M ≪≫ e ≪≫
    Scheme.Modules.pullbackUnitIso θ⟩

open GoodReductionJacobian.AbelianSchemePropertyBundle in
theorem nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces
    {S : Type} [CommRing S] [IsNoetherianRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)
    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).val (pullback.fst f f) (by rw [(L.one _).property]))
          (pullback.snd f f)
          (by
            rw [pullback.lift_fst_assoc, (L.one _).property]
            exact pullback.condition))).obj M.L) (𝟙_ _))
    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).val (by rw [(L.one _).property]))
          (pullback.snd f f)
          (by
            rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T] [Nontrivial T]
    (p : T' →+* T) (hp : Function.Surjective p) (hsmall : RingHom.ker p * IsLocalRing.maximalIdeal
      T' = ⊥)
    (s : Spec (CommRingCat.of T') ⟶ A)
    (hs : Nonempty ((M.pullbackAlong
        (⟨Spec.map (CommRingCat.ofHom p) ≫ s, rfl⟩ : SchemeHomOver ((Spec.map (CommRingCat.ofHom p)
          ≫ s) ≫ f) f)).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of
        S)))) _).L)) :
    Nonempty ((M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ f) f)).L ≅
      (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec (CommRingCat.of
        S)))) _).L) := by
  let : Algebra T' T := p.toAlgebra
  let σ := s ≫ f
  let π := Spec.map (CommRingCat.ofHom p)
  let q := pullback.snd f σ
  let a := pullback.fst f σ
  let G := L.baseChange σ
  let P := prodStr f f
  let ψ : SchemeHomOver σ f := ⟨s, rfl⟩
  have cart := IsPullback.of_hasPullback f σ
  have square := cart.pullbackMap_of_baseChange cart
  let e := square.isoPullback
  let d := e.hom ≫ baseChangeSnd P ψ
  let N := (Scheme.Modules.pullback d).obj M.L
  have first : d ≫ pullback.fst P f = pullback.map q q f f a a σ cart.w.symm cart.w.symm :=
    (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (baseChangeSnd_over_curve P ψ)).trans
      square.isoPullback_hom_fst)
  have last : d ≫ pullback.snd P f = prodStr q q ≫ s := by
    unfold d
    rw [Category.assoc, baseChangeSnd_over_test, ← Category.assoc,
      show e.hom ≫ _ = _ from square.isoPullback_hom_snd]
  let q₀ := pullback.snd q π
  let b := pullback.fst q π
  have red := IsPullback.of_hasPullback q π
  let j := pullback.map q₀ q₀ q q b b π red.w.symm red.w.symm
  have reduced : Nonempty ((Scheme.Modules.pullback j).obj N ≅
      (Scheme.Modules.pullback j).obj (𝟙_ _)) := by
    let z : SchemeHomOver ((π ≫ s) ≫ f) f := ⟨π ≫ s, rfl⟩
    have sq := isPullback_baseChangeSnd P z
    have w : (j ≫ d) ≫ pullback.snd P f = prodStr q₀ q₀ ≫ z.val := by
      rw [Category.assoc, last, ← Category.assoc,
        show j ≫ prodStr q q = prodStr q₀ q₀ ≫ π from (red.pullbackMap_of_baseChange red).w,
        Category.assoc]
    let r := sq.lift (j ≫ d) (prodStr q₀ q₀) w
    obtain ⟨triv⟩ := hs
    exact ⟨(Stacks.Modules.pullbackSquareIso (baseChangeSnd P z) j d r
      (sq.lift_fst _ _ w)).app M.L ≪≫ (Scheme.Modules.pullback r).mapIso triv ≪≫
      Scheme.Modules.pullbackUnitIso r ≪≫ (Scheme.Modules.pullbackUnitIso j).symm⟩
  let u := pullback.fst q (𝟙 _)
  let v := pullback.snd q (𝟙 _)
  have uv : u ≫ q = v := pullback.condition.trans (Category.comp_id _)
  have hov : (u ≫ a) ≫ f = v ≫ σ := by
    rw [Category.assoc, show a ≫ f = q ≫ σ from cart.w, ← Category.assoc, uv]
  let θ := pullback.lift (u ≫ a) (v ≫ s) (hov.trans (Category.assoc v s f).symm)
  have base : θ ≫ P = v ≫ σ := by
    unfold P prodStr θ
    rw [← Category.assoc, pullback.lift_fst]
    exact hov
  let z := G.one (𝟙 _)
  let i := sliceAt q z
  let swap := (pullbackSymmetry q q).hom
  have neutral : v ≫ z.val ≫ a = θ ≫ (L.one P).val := by
    have atBase : z.val ≫ a = (L.one (𝟙 _ ≫ σ)).val :=
      congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_one σ L (𝟙 _))
    rw [atBase]
    exact (congrArg Subtype.val (L.one_natural (𝟙 _ ≫ σ) (v ≫ σ) v
      (by rw [Category.id_comp]))).trans
        (congrArg Subtype.val (L.one_natural P (v ≫ σ) θ base)).symm
  have one : i ≫ d = θ ≫ Cube.F2 L := by
    apply pullback.hom_ext
    · rw [Category.assoc, first, Category.assoc]
      apply pullback.hom_ext <;>
        simp only [P, Cube.F2, prodPairPt_coe, prodFst_coe, prodSnd_coe, i, sliceAt, pullback.map,
          θ, u, v, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      exact neutral
    · rw [Category.assoc, last, Category.assoc]
      simp only [P, Cube.F2, prodPairPt_coe, prodSnd_coe, i, sliceAt, prodStr, θ,
        Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
      exact (Category.assoc u q s).symm.trans (congrArg (· ≫ s) uv)
  have hzero : z.val ≫ q = 𝟙 _ := z.property
  have two : (i ≫ swap) ≫ d = θ ≫ Cube.F1 L := by
    apply pullback.hom_ext
    · rw [Category.assoc, first, Category.assoc θ]
      apply pullback.hom_ext <;>
        simp only [P, Cube.F1, prodPairPt_coe, prodFst_coe, prodSnd_coe, i, sliceAt, pullback.map,
          swap, pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc,
          θ, u, v, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      exact neutral
    · rw [Category.assoc, last, Category.assoc θ]
      simp only [P, Cube.F1, prodPairPt_coe, prodSnd_coe, i, sliceAt, prodStr, θ, swap,
        Category.assoc, pullbackSymmetry_hom_comp_fst_assoc, pullback.lift_snd_assoc,
        pullback.lift_snd, reassoc_of% hzero, v]
  obtain ⟨axis⟩ := localFace σ θ base (face := Cube.F1 L) h₁ (i ≫ swap) d two
  have small : IsLocalRing.maximalIdeal T' * RingHom.ker p = ⊥ := (mul_comm _ _).trans hsmall
  have nil : RingHom.ker p * RingHom.ker p = ⊥ := le_bot_iff.mp
    ((Ideal.mul_mono_left (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top p))).trans small.le)
  obtain ⟨trivialization⟩ :=
    nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
      (B₁ := T') (B₀ := T) hp nil small G (hA.of_isPullback cart) b red
      N (𝟙_ _) (M.isInvertible.pullback d) (Scheme.Modules.IsInvertible.unit _) reduced
      (localFace σ θ base (face := Cube.F2 L) h₂ i d one)
      ⟨(Scheme.Modules.pullbackComp i swap).app N ≪≫ axis⟩
      ⟨Scheme.Modules.pullbackUnitIso i⟩
      ⟨(Scheme.Modules.pullback i).mapIso (Scheme.Modules.pullbackUnitIso swap) ≪≫
        Scheme.Modules.pullbackUnitIso i⟩
  exact ⟨Scheme.Modules.pullbackAlongFactorizationIso (baseChangeSnd P ψ) e.inv d
    (e.inv_hom_id_assoc _) M.L ≪≫ (Scheme.Modules.pullback e.inv).mapIso trivialization ≪≫
    Scheme.Modules.pullbackUnitIso e.inv⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
