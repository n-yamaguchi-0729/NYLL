/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Scheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleClosedImmersionIff
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleNoetherianDescentAffineOpens
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleClosedImmersionPullbackIsoUnitIff

/-! # The finitely presented closed locus of trivial rigidified pullbacks -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open CategoryTheory.MonoidalCategory

theorem unitAcross {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules} (e : X ≅ Y)
    (i : M ≅ (Scheme.Modules.pullback e.hom).obj N) :
    Nonempty (M ≅ 𝟙_ _) ↔ Nonempty (N ≅ 𝟙_ _) := by
  refine ⟨Nonempty.map fun m => ?_, Nonempty.map fun n =>
    i ≪≫ (Scheme.Modules.pullback e.hom).mapIso n ≪≫ Scheme.Modules.pullbackUnitIso _⟩
  exact ((Scheme.Modules.pullbackId _).app N).symm ≪≫
    Scheme.Modules.pullbackAlongFactorizationIso _ _ _ e.inv_hom_id N ≪≫
    (Scheme.Modules.pullback e.inv).mapIso (i.symm ≪≫ m) ≪≫ Scheme.Modules.pullbackUnitIso _

/-- A change of the base ring commutes with testing the class of a family.
The comparison of total spaces is the isomorphism of a pasted pullback square. -/
theorem trivialAt_model {R S : Type} [CommRing R] [CommRing S]
    {A B X Y : Scheme.{0}} {f : A ⟶ Spec (.of R)} {d : B ⟶ Spec (.of S)}
    {g : X ⟶ Spec (.of R)} {b : Y ⟶ Spec (.of S)}
    {ε : SchemeHomOver (𝟙 _) f} {δ : SchemeHomOver (𝟙 _) d}
    (M : RigidifiedLineBundle f ε g) (N : RigidifiedLineBundle d δ b)
    {a : A ⟶ B} {σ : Spec (.of R) ⟶ Spec (.of S)} (ha : IsPullback a f d σ)
    {u : X ⟶ Y} (w : u ≫ b = g ≫ σ)
    (i : M.L ≅ (Scheme.Modules.pullback (pullback.map f g d b a u σ ha.w.symm w.symm)).obj N.L)
    {T : Scheme.{0}} (k : T ⟶ X) :
    M.trivialAt k ↔ N.trivialAt (k ≫ u) := by
  let t := k ≫ g
  let r : SchemeHomOver t g := ⟨k, rfl⟩
  let s : SchemeHomOver (t ≫ σ) b :=
    ⟨k ≫ u, ((Category.assoc k u b).trans (congrArg (k ≫ ·) w)).trans
      (Category.assoc k g σ).symm⟩
  let p := pullback.map f g d b a u σ ha.w.symm w.symm
  have e := (IsPullback.of_hasPullback f t).paste_horiz ha
  have comm : baseChangeSnd f r ≫ p = e.isoPullback.hom ≫ baseChangeSnd d s := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_curve, e.isoPullback_hom_fst]
      unfold p pullback.map
      rw [pullback.lift_fst, ← Category.assoc, baseChangeSnd_over_curve]
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_test,
        ← Category.assoc e.isoPullback.hom, e.isoPullback_hom_snd]
      unfold p pullback.map
      rw [pullback.lift_snd, ← Category.assoc, baseChangeSnd_over_test, Category.assoc]
  rw [M.trivialAt_iff k r.property, N.trivialAt_iff (k ≫ u) s.property]
  exact unitAcross (M := (M.pullbackAlong r).L) (N := (N.pullbackAlong s).L) e.isoPullback
    ((Scheme.Modules.pullback (baseChangeSnd f r)).mapIso i ≪≫
      Stacks.Cech.pullbackSquareIso _ _ _ _ comm N.L)

theorem exists_isClosedImmersion_lfp_chart_iff_of_descent
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) (U : X.affineOpens)
    (R₀ : Type) [CommRing R₀] [IsNoetherianRing R₀] (φ : R₀ →+* R)
    (A₀ : Scheme.{0}) (f₀ : A₀ ⟶ Spec (CommRingCat.of R₀)) (L₀ : RelativeGroupLaw R₀ f₀)
    (X₀ : Scheme.{0}) (g₀ : X₀ ⟶ Spec (CommRingCat.of R₀)) [LocallyOfFiniteType g₀]
    (M₀ : RigidifiedLineBundle f₀ (L₀.one (𝟙 (Spec (CommRingCat.of R₀)))) g₀)
    (a : A ⟶ A₀) (ha : IsPullback a f f₀ (Spec.map (CommRingCat.ofHom φ)))
    (u : ((U : X.Opens) : Scheme.{0}) ⟶ X₀)
    (hu : IsPullback u ((U : X.Opens).ι ≫ g) g₀ (Spec.map (CommRingCat.ofHom φ)))
    (hM : Nonempty ((M.pullbackAlong
      (⟨(U : X.Opens).ι, rfl⟩ : SchemeHomOver ((U : X.Opens).ι ≫ g) g)).L ≅
      (Scheme.Modules.pullback
        (pullback.map f ((U : X.Opens).ι ≫ g) f₀ g₀ a u
          (Spec.map (CommRingCat.ofHom φ)) ha.w.symm hu.w.symm)).obj M₀.L))
    (Z₀ : Scheme.{0}) (ι₀ : Z₀ ⟶ X₀) (hι₀ : IsClosedImmersion ι₀)
    (hZ₀ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R₀)) (ψ : SchemeHomOver t g₀),
        Nonempty ((M₀.pullbackAlong ψ).L ≅
            (RigidifiedLineBundle.unit (c := f₀)
              (ε := L₀.one (𝟙 (Spec (CommRingCat.of R₀)))) t).L) ↔
          ∃ ψ₀ : T ⟶ Z₀, ψ₀ ≫ ι₀ = ψ.val) :
    ∃ (ZU : Scheme.{0}) (ιU : ZU ⟶ ((U : X.Opens) : Scheme.{0})),
        IsClosedImmersion ιU ∧ LocallyOfFinitePresentation ιU ∧
        ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψU : T ⟶ ((U : X.Opens) : Scheme.{0}))
          (hψ : (ψU ≫ (U : X.Opens).ι) ≫ g = t),
          (Nonempty ((M.pullbackAlong (⟨ψU ≫ (U : X.Opens).ι, hψ⟩ : SchemeHomOver t g)).L ≅
              (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
            ∃ ψ₀ : T ⟶ ZU, ψ₀ ≫ ιU = ψU) := by
  have : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian g₀
  have : LocallyOfFinitePresentation ι₀ := inferInstance
  refine ⟨_, pullback.snd ι₀ u, inferInstance, inferInstance, ?_⟩
  rintro T t k rfl
  let r : SchemeHomOver (U.val.ι ≫ g) g := ⟨U.val.ι, rfl⟩
  let s : SchemeHomOver (k ≫ U.val.ι ≫ g) (U.val.ι ≫ g) := ⟨k, rfl⟩
  change M.trivialAt (k ≫ U.val.ι) ↔ _
  rw [M.trivialAt_iff (k ≫ U.val.ι) (postComp r s).property]
  refine Iff.trans (b := (M.pullbackAlong r).trivialAt k) ?_
    ((trivialAt_model (M.pullbackAlong r) M₀ ha hu.w hM.some k).trans
      ((hZ₀ ((k ≫ u) ≫ g₀) ⟨k ≫ u, rfl⟩).trans (liftOnBase ι₀ u k)))
  let j := M.pullbackAlongPullbackAlongIso r s
  exact ⟨Nonempty.map fun e => j ≪≫ e, Nonempty.map fun e => j.symm ≪≫ e⟩

theorem exists_isClosedImmersion_lfp_chart_iff_affineOpens_of_locallyOfFinitePresentation
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g]
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) (U : X.affineOpens) :
    ∃ (ZU : Scheme.{0}) (ιU : ZU ⟶ ((U : X.Opens) : Scheme.{0})),
        IsClosedImmersion ιU ∧ LocallyOfFinitePresentation ιU ∧
        ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψU : T ⟶ ((U : X.Opens) : Scheme.{0}))
          (hψ : (ψU ≫ (U : X.Opens).ι) ≫ g = t),
          (Nonempty ((M.pullbackAlong (⟨ψU ≫ (U : X.Opens).ι, hψ⟩ : SchemeHomOver t g)).L ≅
              (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
            ∃ ψ₀ : T ⟶ ZU, ψ₀ ≫ ιU = ψU) := by
  obtain ⟨S, ring, noeth, φ, B, d, H, proper, Y, b, finite, N, a, ha, u, hu, -, i⟩ :=
    exists_noetherian_descent_affineOpens L hA g M U
  exact (exists_isClosedImmersion_forall_nonempty_pullbackAlong_iso_unit_iff_of_isNoetherianRing
    H proper b N).elim fun Z facts =>
      facts.elim fun j closed => exists_isClosedImmersion_lfp_chart_iff_of_descent
        L g M U S φ B d H Y b N a ha u hu i Z j closed.1 closed.2

theorem
    exists_isClosedImmersion_locallyOfFinitePresentation_forall_iff_of_locallyOfFinitePresentation
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g]
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver t g),
        Nonempty ((M.pullbackAlong ψ).L ≅
            (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
          ∃ ψ₀ : T ⟶ Z, ψ₀ ≫ ι = ψ.val := by
  exact exists_isClosedImmersion_lfp_iff_of_forall_affineOpens_chart L hA g M
    (exists_isClosedImmersion_lfp_chart_iff_affineOpens_of_locallyOfFinitePresentation L hA g M)

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
