/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseFacesPullbackCubeIff
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleRigidifiedCubePullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBasePullbackUnitStage
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBasePullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseEquivalence
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPInjRelPicardPresheaf
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! Finitely generated subalgebra models for rigidified line bundles. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open LFP Filter

/-- A noetherian cube with three locally trivial faces. Trivializing the cube
proves the specified conclusion over the original base. -/
abbrev NoetherianCubeReduction (P : Prop) : Prop :=
    ∃ (S₀ : Type) (_ : CommRing S₀) (_ : IsNoetherianRing S₀) (A₀ : Scheme) (f₀ : A₀ ⟶ Spec
      (CommRingCat.of S₀))
      (L₀ : RelativeGroupLaw S₀ f₀) (_ : AbelianSchemePropertyBundle S₀ f₀)
      (M₀ : RigidifiedLineBundle (prodStr f₀ f₀) ((L₀.prod L₀).one (𝟙 (Spec (CommRingCat.of S₀))))
        f₀),
      LocIsoOnBase (prodStr f₀ f₀)
        ((Scheme.Modules.pullback
          (pullback.lift
            (pullback.lift (L₀.one (prodStr f₀ f₀)).val (pullback.fst f₀ f₀)
              (by rw [(L₀.one _).property]))
            (pullback.snd f₀ f₀)
            (by
              rw [pullback.lift_fst_assoc, (L₀.one _).property]
              exact pullback.condition))).obj M₀.L) (𝟙_ _) ∧
      LocIsoOnBase (prodStr f₀ f₀)
        ((Scheme.Modules.pullback
          (pullback.lift
            (pullback.lift (pullback.fst f₀ f₀) (L₀.one (prodStr f₀ f₀)).val
              (by rw [(L₀.one _).property]))
            (pullback.snd f₀ f₀)
            (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M₀.L) (𝟙_ _) ∧
      LocIsoOnBase (prodStr f₀ f₀)
        ((Scheme.Modules.pullback
          (pullback.lift (𝟙 _) (L₀.one (prodStr f₀ f₀)).val
            (by rw [Category.id_comp, (L₀.one _).property]))).obj M₀.L) (𝟙_ _) ∧
      (Nonempty (M₀.L ≅ (RigidifiedLineBundle.unit (c := prodStr f₀ f₀) (ε := (L₀.prod L₀).one (𝟙
        (Spec (CommRingCat.of S₀)))) f₀).L) → P)

section

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (.of R))

/-- Test a single face after a coefficient extension. -/
def unitAfter (N : X.Modules) {B : Type} [CommRing B] (r : R →+* B) : Prop :=
  let b := Spec.map (CommRingCat.ofHom r)
  LocIsoOnBase (pullback.snd q b) ((Scheme.Modules.pullback (pullback.fst q b)).obj N) (𝟙_ _)

theorem unitAfterComp (N : X.Modules) {B D : Type} [CommRing B] [CommRing D]
    (r : R →+* B) (d : B →+* D) (h : unitAfter q N r) : unitAfter q N (d.comp r) := by
  let b := Spec.map (CommRingCat.ofHom r)
  let t := Spec.map (CommRingCat.ofHom (d.comp r))
  let u := Spec.map (CommRingCat.ofHom d)
  let ψ : SchemeHomOver t b := ⟨u, by
    dsimp only [u, b, t]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
  let F := baseChangeSnd q ψ
  let e := Scheme.Modules.pullbackAlongFactorizationIso _ F _ (baseChangeSnd_over_curve q ψ) N
  intro x
  obtain ⟨U, hx, ⟨j⟩⟩ := LocIsoOnBase.pullback_of_comp_eq (g := pullback.snd q b)
    (pullback.snd q t) F u (baseChangeSnd_over_test q ψ) h x
  let P := Scheme.Modules.pullback ((pullback.snd q t) ⁻¹ᵁ U).ι
  exact ⟨U, hx, ⟨P.mapIso e ≪≫ j ≪≫ P.mapIso (Scheme.Modules.pullbackUnitIso F)⟩⟩

end

theorem eventualUnit {S : Type} [CommRing S] (i : FGSubalgebra ℤ S) {X : Scheme.{0}}
    (q : X ⟶ Spec (.of ↥i.val)) [QuasiCompact q] [QuasiSeparated q]
    {N : X.Modules} (line : Scheme.Modules.IsInvertible N)
    (h : unitAfter q N (inclusionAt ℤ S i)) :
    ∀ᶠ k : FGSubalgebra ℤ S in Filter.atTop, ∃ hk : i ≤ k,
      unitAfter q N (transition ℤ S i k hk) := by
  obtain ⟨j, le, good⟩ :=
    exists_locIsoOnBase_pullback_unit_stage_of_locIsoOnBase_pullback_unit_of_isDirectLimit
      (transition ℤ S) (inclusionAt ℤ S) (stagesExhaust ℤ S) i q N line h
  exact (Filter.eventually_ge_atTop j).mono fun k jk =>
    ⟨le.trans jk, unitAfterComp q N (transition ℤ S i j le) (transition ℤ S j k jk) good⟩

/-- A cartesian intermediate model factors the original comparison without
choosing coordinates on any of the three copies of the group. -/
theorem unitThroughModel {X Y Z B D : Scheme.{0}} {u : X ⟶ Z}
    {v : Y ⟶ Z} {y : Y ⟶ B} {z : Z ⟶ D} {b : B ⟶ D}
    (sq : IsPullback v y z b) (x : X ⟶ B) (w : u ≫ z = x ≫ b)
    {M : X.Modules} {N : Z.Modules} (e : M ≅ (Scheme.Modules.pullback u).obj N)
    (triv : (Scheme.Modules.pullback v).obj N ≅ 𝟙_ _) :
    Nonempty (M ≅ 𝟙_ _) := by
  let p := sq.lift u x w
  exact ⟨e ≪≫ Scheme.Modules.pullbackAlongFactorizationIso u p v (sq.lift_fst _ _ w) N ≪≫
    (Scheme.Modules.pullback p).mapIso triv ≪≫ Scheme.Modules.pullbackUnitIso p⟩

theorem exists_isNoetherianRing_model_of_fg_subalgebra_model_of_locIsoOnBase_unit_faces
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f)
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
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))
    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).val
          (by rw [Category.id_comp, (L.one _).property]))).obj M.L) (𝟙_ _))
    (S₁ : Subalgebra ℤ S) (hS₁ : S₁.FG)
      (A₁ : Scheme.{0}) (f₁ : A₁ ⟶ Spec (CommRingCat.of ↥S₁)) (L₁ : RelativeGroupLaw ↥S₁ f₁)
      (hA₁ : AbelianSchemePropertyBundle ↥S₁ f₁)
      (a : A ⟶ A₁) (ha : IsPullback a f f₁ (Spec.map (CommRingCat.ofHom S₁.val.toRingHom)))
      (hLa : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f),
        (L.mul t P Q).val ≫ a = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom S₁.val.toRingHom))
          ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
          ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val)
      (M₁ : RigidifiedLineBundle (prodStr f₁ f₁) ((L₁.prod L₁).one (𝟙 (Spec (CommRingCat.of ↥S₁))))
        f₁)
    (hM : Nonempty (M.L ≅ (Scheme.Modules.pullback (Cube.aaa S₁.val.toRingHom a ha)).obj M₁.L)) :
    NoetherianCubeReduction (Nonempty (M.L ≅ 𝟙_ _)) := by
  obtain ⟨e⟩ := hM
  have : IsProper f₁ := hA₁.proper
  let i : FGSubalgebra ℤ S := ⟨S₁, hS₁⟩
  let q := prodStr f₁ f₁
  have : QuasiCompact q := inferInstanceAs (QuasiCompact (prodStr f₁ f₁))
  have : QuasiSeparated q := inferInstanceAs (QuasiSeparated (prodStr f₁ f₁))
  have faces := locIsoOnBase_faces_pullback_cube_iff_of_isPullback
    L₁ S₁.val.toRingHom L a ha hLa M₁.L
  have transferFace (p : pullback f f ⟶ pullback (prodStr f f) f)
      (h : LocIsoOnBase (prodStr f f) ((Scheme.Modules.pullback p).obj M.L) (𝟙_ _)) :
      LocIsoOnBase (prodStr f f) ((Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pullback (Cube.aaa S₁.val.toRingHom a ha)).obj M₁.L)) (𝟙_ _) := by
    intro s
    obtain ⟨U, hs, ⟨iso⟩⟩ := h s
    exact ⟨U, hs, ⟨(Scheme.Modules.pullback _).mapIso
      ((Scheme.Modules.pullback p).mapIso e.symm) ≪≫ iso⟩⟩
  have left := eventualUnit i q (M₁.isInvertible.pullback (Cube.F1 L₁))
    (faces.1.mp (transferFace (Cube.F1 L) h₁))
  have right := eventualUnit i q (M₁.isInvertible.pullback (Cube.F2 L₁))
    (faces.2.1.mp (transferFace (Cube.F2 L) h₂))
  have last := eventualUnit i q (M₁.isInvertible.pullback (Cube.F3 L₁))
    (faces.2.2.mp (transferFace (Cube.F3 L) h₃))
  obtain ⟨k, ⟨ik, m⟩, ⟨_, n⟩, ⟨_, o⟩⟩ := (left.and (right.and last)).exists
  have : Algebra.FiniteType ℤ ↥k.val := (Subalgebra.fg_iff_finiteType _).mp k.property
  have : IsNoetherianRing ↥k.val := Algebra.FiniteType.isNoetherianRing ℤ _
  let r := transition ℤ S i k ik
  let σ := Spec.map (CommRingCat.ofHom r)
  let G := L₁.baseChange σ
  let b := pullback.fst f₁ σ
  have cart := IsPullback.of_hasPullback f₁ σ
  have law := fun (T : Scheme.{0}) (t : T ⟶ Spec (.of ↥k.val))
      (P Q : SchemeHomOver t (pullback.snd f₁ σ)) =>
    congrArg Subtype.val (L₁.baseChangePointToBase_mul σ t P Q)
  obtain ⟨N, eq⟩ := exists_rigidified_cube_pullback_of_isPullback L₁ r G b cart law M₁
  have atK := locIsoOnBase_faces_pullback_cube_iff_of_isPullback L₁ r G b cart law M₁.L
  refine ⟨↥k.val, inferInstance, inferInstance, _, _, G, hA₁.of_isPullback cart, N, ?_, ?_, ?_, ?_⟩
  · rw [eq]; exact atK.1.mpr m
  · rw [eq]; exact atK.2.1.mpr n
  · rw [eq]; exact atK.2.2.mpr o
  · rintro ⟨triv⟩
    let ψ := Spec.map (CommRingCat.ofHom (inclusionAt ℤ S k))
    have comp : ψ ≫ σ = Spec.map (CommRingCat.ofHom S₁.val.toRingHom) := by
      dsimp only [ψ, σ]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    have big := (Cube.square S₁.val.toRingHom a ha).pullbackMap_of_baseChange ha
    have mid := (Cube.square r b cart).pullbackMap_of_baseChange cart
    exact unitThroughModel (u := Cube.aaa S₁.val.toRingHom a ha) mid
      ((pullback.fst (prodStr f f) f ≫ prodStr f f) ≫ ψ)
      (by rw [Category.assoc, comp]; exact big.w) e (eqToIso eq.symm ≪≫ triv)

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
