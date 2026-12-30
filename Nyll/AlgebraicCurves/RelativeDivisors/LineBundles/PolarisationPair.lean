/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Tactic.Ring
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.IEqKerLiftSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackLineBundlePullbackIso
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapOpenImmersion
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.ChangeBaseSubscheme
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqIdMemOpens

/-! # Polarisation by a marked point and an étale multisection -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open SmoothProperCurve RelPicard

private theorem multiple {C S T : Scheme.{u}} {f : C ⟶ S} [IsSeparated f]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ f)]
    {t : T ⟶ S} {d : ℕ} (D : RelEffCartierDiv f d t) (inside : D.SupportedIn U) (n : ℕ) :
    ∃ E : RelEffCartierDiv f (n * d) t, E.SupportedIn U ∧ E.I = D.I ^ n := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, pow_zero, Scheme.IdealSheafData.one_eq_top]
    refine ⟨empty f t, ?_, empty_I f t⟩
    intro z hz
    rw [empty_I, Scheme.IdealSheafData.support_top] at hz
    exact False.elim hz
  | succ n ih =>
    obtain ⟨E, loc, eq⟩ := ih
    rw [Nat.succ_mul, pow_succ, ← eq]
    obtain ⟨G, prod, supported⟩ := exists_supportedIn_I_eq_mul_of_supportedIn U E D loc inside
    exact ⟨G, supported, prod⟩

private theorem identityKernel {C B S : Scheme.{u}} {c : C ⟶ S}
    (a : B ⟶ pullback c (𝟙 S)) (z : B ⟶ C) [IsClosedImmersion z]
    (h : a ≫ pullback.fst c (𝟙 S) = z) :
    a.ker = z.ker.comap (pullback.fst c (𝟙 S)) := by
  have sq : IsPullback a (𝟙 B) (pullback.fst c (𝟙 S)) z :=
    IsPullback.of_vert_isIso ⟨h.trans (Category.id_comp z).symm⟩
  exact Stacks.Hilbert.ker_of_isPullback sq

private theorem sectionKernel {R : Type u} [CommRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsSeparated c] (ε : SchemeHomOver (𝟙 _) c) :
    sectionIdeal c ε (𝟙 _) = ε.val.ker.comap (pullback.fst c (𝟙 _)) := by
  have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
  have : IsClosedImmersion ε.val := IsClosedImmersion.of_comp _ c
  apply identityKernel (rigSection c (𝟙 _) ε) ε.val
  rw [rigSection, pullback.lift_fst, Category.id_comp]

private theorem familyIdeal {C S T : Scheme.{u}} {c : C ⟶ S} {n : ℕ}
    (E : RelEffCartierDiv c n (𝟙 S)) (J : C.IdealSheafData)
    (eq : E.I = J.comap (pullback.fst c (𝟙 S))) (t : T ⟶ S) {u : T ⟶ S} (h : t ≫ 𝟙 S = u) :
    (E.pullbackAlong t h).I = J.comap (pullback.fst c u) := by
  change E.I.comap (mapOnProdOver c t h) = _
  rw [eq, ← Scheme.IdealSheafData.comap_comp, mapOnProdOver_fst]

private theorem extendedIdeal {C S T : Scheme.{u}} {c : C ⟶ S} {n : ℕ}
    (E : RelEffCartierDiv c n (𝟙 S)) (J : C.IdealSheafData)
    (eq : E.I = J.comap (pullback.fst c (𝟙 S))) (s : T ⟶ S) :
    (changeBaseOfIdentity s E).I =
      (J.comap (pullback.fst c s)).comap (pullback.fst (pullback.snd c s) (𝟙 T)) := by
  rw [changeBaseOfIdentity, changeBaseEquiv_symm_ideal, familyIdeal E J eq,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    pullbackLeftPullbackSndIso_hom_fst]

theorem exists_polarisation_pair_of_block
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val.base ⊆ (U : Set C))
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.FaithfullyFlat R A]
    (B₀ : Type u) [CommRing B₀] [Algebra R B₀] [Module.Finite R B₀] [Algebra.Etale R B₀]
    (d : ℕ) (φ₀ : TensorProduct R A B₀ ≃ₐ[A] (Fin d → A))
    (z₀ : Spec (CommRingCat.of B₀) ⟶ C) [IsClosedImmersion z₀]
    (hz₀ : z₀ ≫ c = Spec.map (CommRingCat.ofHom (algebraMap R B₀)))
    (hz₀U : Set.range z₀.base ⊆ (U : Set C))
    (r r' ρ : ℕ) (hρ : ρ = r + r' * d) :
    ∃ (zA : Spec (CommRingCat.of (TensorProduct R A B₀)) ⟶ pullback (baseChange R c A) (𝟙 (Spec
      (CommRingCat.of A))))
      (_ : IsClosedImmersion zA)
      (_ : zA ≫ pullback.fst (baseChange R c A) (𝟙 (Spec (CommRingCat.of A))) ≫ pullback.fst c
        (specMap R A) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B :=
          B₀)).toRingHom) ≫ z₀)
      (_ : zA ≫ pullback.snd (baseChange R c A) (𝟙 (Spec (CommRingCat.of A))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (TensorProduct R A B₀))))
      (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R))))
      (E' : RelEffCartierDiv (baseChange R c A) ρ (𝟙 (Spec (CommRingCat.of A)))),
      E.SupportedIn U ∧ E'.SupportedIn (pullback.fst c (specMap R A) ⁻¹ᵁ U) ∧
      E.I = (sectionIdeal c ε (𝟙 (Spec (CommRingCat.of R)))) ^ r *
        ((pullback.lift z₀ (Spec.map (CommRingCat.ofHom (algebraMap R B₀)))
          (by rw [Category.comp_id]; exact hz₀)).ker) ^ r' ∧
      E'.I = (sectionIdeal (baseChange R c A) (sectionBaseChange A ε) (𝟙 (Spec (CommRingCat.of
        A)))) ^ r * zA.ker ^ r' ∧
      (∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of A)), ((E'.pullbackAlong t (Category.comp_id
        t)).I).IsInvertible) ∧
      (∀ ⦃T T' : Scheme.{u}⦄ {t : T ⟶ Spec (CommRingCat.of A)} {t' : T' ⟶ Spec (CommRingCat.of A)}
        (ψ : SchemeHomOver t' t),
        Nonempty ((Scheme.Modules.pullback (baseChangeSnd (baseChange R c A) ψ)).obj
          (E'.pullbackAlong t (Category.comp_id t)).lineBundle ≅ (E'.pullbackAlong t'
            (Category.comp_id t')).lineBundle)) ∧
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (sΩ : Spec (CommRingCat.of Ω) ⟶ Spec
        (CommRingCat.of A))
        (φ : pullback (baseChange R c A) sΩ ≅ pullback c (sΩ ≫ specMap R A)),
        φ.hom ≫ pullback.fst c (sΩ ≫ specMap R A) =
          pullback.fst (baseChange R c A) sΩ ≫ pullback.fst c (specMap R A) →
        Nonempty ((Scheme.Modules.pullback φ.hom).obj
            (E.pullbackAlong (sΩ ≫ specMap R A) (Category.comp_id _)).lineBundle ≅
          (E'.pullbackAlong sΩ (Category.comp_id sΩ)).lineBundle)) := by
  subst ρ
  let s := specMap R A
  let F := pullback.fst c s
  let p := baseChange R c A
  let V := F ⁻¹ᵁ U
  have : IsSeparated p := inferInstanceAs (IsSeparated (pullback.snd c s))
  have : SmoothOfRelativeDimension 1 (V.ι ≫ p) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {X Y : Scheme.{u}} (a : X ⟶ Y) => SmoothOfRelativeDimension 1 a)
      ((isPullback_morphismRestrict F U).paste_vert (IsPullback.of_hasPullback c s)) inferInstance
  let u := Spec.map (CommRingCat.ofHom (algebraMap A (TensorProduct R A B₀)))
  let v := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B₀)).toRingHom)
  have tensor : IsPullback v u (z₀ ≫ c) s := by
    rw [hz₀]
    have left := pullbackSpecIso_inv_fst' R A B₀
    have right := pullbackSpecIso_inv_snd R A B₀
    refine (IsPullback.of_iso_pullback ⟨?_⟩ (pullbackSpecIso R A B₀).symm left right).flip
    rw [← left, ← right, Category.assoc, Category.assoc, pullback.condition]
  let H := pullback.fst p (𝟙 _) ≫ F
  let q := pullback.snd p (𝟙 _)
  have space : IsPullback H q c s := by
    have hv : pullback.fst p (𝟙 _) ≫ p = q :=
      pullback.condition.trans (Category.comp_id _)
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.fst p (𝟙 _))) rfl hv
    unfold H
    rw [Category.assoc, show F ≫ c = p ≫ s from pullback.condition, ← Category.assoc, hv]
  have comm : (v ≫ z₀) ≫ c = u ≫ s := (Category.assoc _ _ _).trans tensor.w
  let z := space.lift (v ≫ z₀) u comm
  have zH : z ≫ H = v ≫ z₀ := space.lift_fst _ _ _
  have zq : z ≫ q = u := space.lift_snd _ _ _
  have cart : IsPullback z v H z₀ := by
    refine (IsPullback.of_bot ?_ zH.symm space).flip
    rw [zq]
    exact tensor
  have : IsClosedImmersion z :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) cart.flip inferInstance
  obtain ⟨B, block, hB⟩ := exists_I_eq_ker_lift_and_supportedIn_of_finite_etale
    R c U A B₀ d φ₀ z₀ hz₀ hz₀U
  let a := 𝟙 (Spec (.of R)) ≫ ε.val
  have ha : a ≫ c = 𝟙 _ := by unfold a; rw [Category.id_comp, ε.property]
  have loc := supportedIn_ofPoint a ha U (fun b => hεU ⟨(𝟙 (Spec (.of R))) b, rfl⟩)
  have multiplicity := multiple U _ loc r
  rw [Nat.mul_one] at multiplicity
  obtain ⟨P, hP, marked⟩ := multiplicity
  obtain ⟨Q, hQ, power⟩ := multiple U B hB r'
  obtain ⟨E, prod, inside⟩ := exists_supportedIn_I_eq_mul_of_supportedIn U P Q hP hQ
  have formula : E.I = sectionIdeal c ε (𝟙 _) ^ r * B.I ^ r' := by
    exact prod.trans (congrArg₂ (· * ·) marked power)
  let J := ε.val.ker ^ r * z₀.ker ^ r'
  have blockIdeal : B.I = z₀.ker.comap (pullback.fst c (𝟙 _)) := by
    rw [block]
    apply identityKernel
    exact pullback.lift_fst _ _ _
  have source : E.I = J.comap (pullback.fst c (𝟙 _)) := by
    rw [formula, sectionKernel, blockIdeal]
    unfold J
    rw [Stacks.IdealSheaf.comap_mul, Stacks.IdealSheaf.comap_pow, Stacks.IdealSheaf.comap_pow]
  let E' := changeBaseOfIdentity s E
  have target : E'.I = (J.comap F).comap (pullback.fst p (𝟙 _)) := extendedIdeal E J source s
  have inside' : E'.SupportedIn V := by
    intro b hb
    rw [target, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at hb
    obtain ⟨y, hy⟩ := (pullback.fst c (𝟙 _)).surjective (F (pullback.fst p (𝟙 _) b))
    have mem : y ∈ E.I.support := by
      rw [source, Scheme.IdealSheafData.support_comap]
      change pullback.fst c (𝟙 _) y ∈ J.support
      rw [hy]
      exact hb
    change F (pullback.fst p (𝟙 _) b) ∈ U
    rw [← hy]
    exact inside mem
  refine ⟨z, inferInstance, zH, zq, E, E', inside, inside', ?_, ?_, ?_, ?_, ?_⟩
  · rw [formula, block]
  · have : IsClosedImmersion (ε.val ≫ c) := by rw [ε.property]; infer_instance
    have : IsClosedImmersion ε.val := IsClosedImmersion.of_comp _ c
    have sec := Stacks.Hilbert.ker_of_isPullback
      (isPullback_sectionBaseChange ε A)
    have blk := Stacks.Hilbert.ker_of_isPullback cart
    rw [target, ← Scheme.IdealSheafData.comap_comp]
    unfold J
    rw [Stacks.IdealSheaf.comap_mul,
      Stacks.IdealSheaf.comap_pow, Stacks.IdealSheaf.comap_pow, sectionKernel, sec,
      ← Scheme.IdealSheafData.comap_comp, blk]
  · intro T t
    exact isInvertible_I_of_supportedIn V _ (inside'.pullbackAlong t (Category.comp_id t))
  · exact fun _ _ _ _ ψ =>
      nonempty_pullback_lineBundle_pullbackAlong_iso_of_supportedIn A p V E' inside' ψ
  · intro Ω _ _ t e he
    have inv := isInvertible_I_of_supportedIn U _
      (inside.pullbackAlong (t ≫ s) (Category.comp_id _))
    obtain ⟨iso⟩ := inv.nonempty_pullback_invModule_iso e.hom (inv.comap_of_isOpenImmersion e.hom)
    refine ⟨iso ≪≫ eqToIso ?_⟩
    change (((E.pullbackAlong (t ≫ s) (Category.comp_id _)).I.comap e.hom).invModule) =
      (E'.pullbackAlong t (Category.comp_id t)).I.invModule
    rw [familyIdeal E J source, familyIdeal E' _ target, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, he]

end AlgebraicGeometry.RelEffCartierDiv
