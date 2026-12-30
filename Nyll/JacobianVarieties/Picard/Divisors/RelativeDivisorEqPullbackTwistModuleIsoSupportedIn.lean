/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleRigidifyPullbackTensorIso
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullbackSupportedIn
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn

public import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorSupportedInRigidifyIso
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Descent of the residual divisor on a supported Picard chart -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

namespace SupportedChart

variable {R : Type u} [CommRing R] {C T V : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)} {v : V ⟶ Spec (.of R)}

theorem descendVanishing (ψ : SchemeHomOver v t)
    {M : (pullback c t).Modules} {N : (pullback c v).Modules}
    (i : N ≅ (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj M)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ V)
    (h : ∀ W : (pullback (pullback.snd c v) s).TwoAffineOpenCover,
      Subsingleton (W.sectionsOf (fibreAt c v s) (fibreModule c v s N)).H1)
    (W : (pullback (pullback.snd c t) (s ≫ ψ.val)).TwoAffineOpenCover) :
    Subsingleton (W.sectionsOf (fibreAt c t (s ≫ ψ.val)) (fibreModule c t (s ≫ ψ.val) M)).H1 := by
  let f := pullback.fst (pullback.snd c v) s
  have square := (IsPullback.of_hasPullback (pullback.snd c v) s).paste_horiz
    (isPullback_baseChangeSnd c ψ)
  let e := (Scheme.Modules.pullback f).mapIso i ≪≫
    (Scheme.Modules.pullbackComp f (baseChangeSnd c ψ)).app M ≪≫
    Scheme.Modules.pullbackAlongFactorizationIso _ _ _ square.isoPullback_hom_fst M
  obtain ⟨A, _, _, _, ⟨a⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c v s) (fibreAt c t (s ≫ ψ.val)) square.isoPullback square.isoPullback_hom_snd W
    (fibreModule c t (s ≫ ψ.val) M) (fibreModule c v s N) e
  have := h A
  exact a.symm.toEquiv.subsingleton

private noncomputable def removeFactor {X : Scheme.{u}} {A B D E : X.Modules}
    (i : A ⊗ B ≅ D) (p : B ⊗ E ≅ 𝟙_ X.Modules) : A ≅ D ⊗ E :=
  (ρ_ A).symm ≪≫ (Iso.refl A ⊗ᵢ p.symm) ≪≫ (α_ A B E).symm ≪≫ (i ⊗ᵢ Iso.refl E)

/-- Reconstruct the residual divisor class, taking as base factor the original
restriction to the section before rigidification. -/
theorem residual {g e r : ℕ} (L : RigidifiedLineBundle c ε t)
    {I : (pullback c t).IdealSheafData} (hi : I.IsInvertible)
    {B : RelEffCartierDiv c e t} (hb : B.I.IsInvertible)
    (A : RelEffCartierDiv c g t) (ha : A.I.IsInvertible)
    (D : RelEffCartierDiv c r t) (eq : D.I = A.I * B.I)
    (line : Nonempty (Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
      (D.lineBundle ⊗ I.module) ≅ L.L)) :
    ∃ N : T.Modules, Scheme.Modules.IsInvertible N ∧
      Nonempty (A.lineBundle ≅ (L.L ⊗ (I.invModule ⊗ B.idealModule)) ⊗
        (Scheme.Modules.pullback (pullback.snd c t)).obj N) := by
  let q := pullback.snd c t
  let X := D.lineBundle ⊗ I.module
  let N := (Scheme.Modules.pullback (rigSection c t ε)).obj X
  have hd : D.I.IsInvertible := by rw [eq]; exact ha.mul hb
  have hn : Scheme.Modules.IsInvertible N :=
    (hd.isInvertible_invModule.tensor hi.isInvertible_module).pullback _
  refine ⟨N, hn, ?_⟩
  let p : (Scheme.Modules.pullback q).obj (Scheme.Modules.tensorDual N) ⊗
      (Scheme.Modules.pullback q).obj N ≅ 𝟙_ _ :=
    (β_ _ _) ≪≫ (Scheme.Modules.pullbackTensorObjIso q _ _).symm ≪≫
      (Scheme.Modules.pullback q).mapIso hn.dual.2.some ≪≫ Scheme.Modules.pullbackTensorUnitObjIso q
  let undo := removeFactor
    (show X ⊗ (Scheme.Modules.pullback q).obj (Scheme.Modules.tensorDual N) ≅ L.L from line.some) p
  let recover := removeFactor
    (show D.lineBundle ⊗ I.module ≅ _ from undo) hi.isInvertible_module.dual.2.some
  let add : A.lineBundle ⊗ B.lineBundle ≅ D.lineBundle :=
    (ha.nonempty_mul_invModule_iso_tensor hb).some.symm ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.invModule eq.symm)
  let pair : B.lineBundle ⊗ B.idealModule ≅ 𝟙_ _ :=
    (β_ _ _) ≪≫ hb.isInvertible_module.dual.2.some
  exact ⟨removeFactor (add ≪≫ recover) pair ≪≫ (α_ _ _ _) ≪≫ (α_ _ _ _) ≪≫
    (Iso.refl _ ⊗ᵢ (β_ _ _)) ≪≫ (α_ _ _ _).symm⟩

theorem product {g e r : ℕ} (B : RelEffCartierDiv c e (𝟙 _))
    (D : RelEffCartierDiv c r t) (A : RelEffCartierDiv c g t)
    (eq : D.I = A.I * (B.pullbackAlong t (Category.comp_id _)).I)
    (ψ : SchemeHomOver v t) :
    (D.pullbackAlong ψ.val ψ.property).I = (A.pullbackAlong ψ.val ψ.property).I *
      (B.pullbackAlong v (Category.comp_id _)).I := by
  obtain ⟨f, rfl⟩ := ψ
  have h : (B.pullbackAlong t (Category.comp_id _)).pullbackAlong f rfl =
      B.pullbackAlong (f ≫ t) (Category.comp_id _) := B.pullbackAlong_comp _ _ _ _
  rw [← h]
  change D.I.comap _ = A.I.comap _ * (B.pullbackAlong t (Category.comp_id t)).I.comap _
  rw [eq, Stacks.IdealSheaf.comap_mul]

/-- Both decompositions determine the same residual ideal by uniqueness on
the test scheme. No uniqueness statement on the ambient open is needed. -/
theorem compare [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (L : RigidifiedLineBundle c ε t) {g e r : ℕ}
    (B : RelEffCartierDiv c e (𝟙 _)) (hb : B.SupportedIn U)
    (W : T.Opens) (ψ : SchemeHomOver v t) (φ : V ⟶ (W : Scheme.{u})) (hφ : φ ≫ W.ι = ψ.val)
    (D : RelEffCartierDiv c r (W.ι ≫ t)) (A : RelEffCartierDiv c g (W.ι ≫ t))
    (eq : D.I = A.I * (B.pullbackAlong (W.ι ≫ t) (Category.comp_id _)).I)
    (ha : A.SupportedIn U)
    (D' : RelEffCartierDiv c r v) (A' : RelEffCartierDiv c g v)
    (eq' : D'.I = A'.I * (B.pullbackAlong v (Category.comp_id _)).I)
    (ha' : A'.SupportedIn U)
    {I : (pullback c v).IdealSheafData} (hi : I.IsInvertible)
    (line : Nonempty (Scheme.Modules.rigidify (rigSection c v ε) (pullback.snd c v)
      (D'.lineBundle ⊗ I.module) ≅ (L.pullbackAlong ψ).L))
    (transport : ∀ p : SchemeHomOver v (W.ι ≫ t), D.SupportedIn U →
      Nonempty (Scheme.Modules.rigidify (rigSection c v ε) (pullback.snd c v)
        ((D.pullbackAlong p.val p.property).lineBundle ⊗ I.module) ≅
        ((L.pullbackAlong (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ t) t)).pullbackAlong p).L))
    {Z : RelEffCartierDiv c g v}
    (uniq : ∀ (A : RelEffCartierDiv c g v) (N : V.Modules), Scheme.Modules.IsInvertible N →
      A.SupportedIn U → Nonempty (A.lineBundle ≅ ((L.pullbackAlong ψ).L ⊗
        (I.invModule ⊗ (B.pullbackAlong v (Category.comp_id _)).idealModule)) ⊗
          (Scheme.Modules.pullback (pullback.snd c v)).obj N) → A.I = Z.I) :
    D' = D.pullbackAlong φ (by rw [← Category.assoc, hφ]; exact ψ.property) := by
  let j : SchemeHomOver (W.ι ≫ t) t := ⟨W.ι, rfl⟩
  let p : SchemeHomOver v (W.ι ≫ t) := ⟨φ, by rw [← Category.assoc, hφ]; exact ψ.property⟩
  have hp : postComp j p = ψ := Subtype.ext hφ
  have hd : D.SupportedIn U := by
    unfold RelEffCartierDiv.SupportedIn
    rw [eq, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    exact Set.union_subset ha (hb.pullbackAlong _ _)
  obtain ⟨a⟩ := transport p hd
  let b := a ≪≫ L.pullbackAlongPullbackAlongIso j p ≪≫
    eqToIso (congrArg (fun f : SchemeHomOver v t => (L.pullbackAlong f).L) hp)
  have hB := (B.pullbackAlong v (Category.comp_id _)).isInvertible_I_of_supportedIn U
    (hb.pullbackAlong _ _)
  have hA := ha.pullbackAlong p.val p.property
  have mul := product B D A eq p
  obtain ⟨N, hn, n⟩ :=
    residual (L.pullbackAlong ψ) (B := B.pullbackAlong v (Category.comp_id _)) hi hB A'
    (A'.isInvertible_I_of_supportedIn U ha') D' eq' line
  obtain ⟨P, ht, m⟩ := residual (L.pullbackAlong ψ) (B := B.pullbackAlong v (Category.comp_id _))
    hi hB (A.pullbackAlong p.val p.property)
    (RelEffCartierDiv.isInvertible_I_of_supportedIn U _ hA) _ mul ⟨b⟩
  apply RelEffCartierDiv.ext
  exact eq'.trans ((congrArg (fun J => J * (B.pullbackAlong v (Category.comp_id _)).I)
    ((uniq _ N hn ha' n).trans (uniq _ P ht hA m).symm)).trans mul.symm)

end SupportedChart

/-- The maximal open contains the test scheme image and the corresponding
divisor agrees with the pullback along every factorization. -/
theorem relEffCartierDiv_eq_pullbackAlong_of_twistModule_iso_of_supportedIn_of_zeroScheme
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R)) [IsProper c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)] (hεU : Set.range ε.val ⊆ (U : Set C))
    (g e r : ℕ) (hr : g + e = r) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDγ :
      Dγ.SupportedIn U)
    (hsect : ∀ ⦃V : Scheme.{u}⦄ (u : V ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType u] (M :
      (pullback c u).Modules),
      Scheme.Modules.IsInvertible M →
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ V) (𝒲 : (pullback (pullback.snd c u)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H0 = 1) →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ V)
        (σ : 𝟙_ (pullback c (x ≫ u)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x
          rfl)).obj M), σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ u), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U) →
      ∃ (D₀ : RelEffCartierDiv c g u) (N : V.Modules), Scheme.Modules.IsInvertible N ∧
        Nonempty (D₀.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N) ∧
        ∀ (d' : ℕ) (D' : RelEffCartierDiv c d' u) (N' : V.Modules), Scheme.Modules.IsInvertible N'
          → D'.SupportedIn U →
          Nonempty (D'.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N') → D'.I
            = D₀.I)
    (hZfibγ : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule))),
            σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U)
    (hH0one : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) (L : RigidifiedLineBundle c ε
      t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id
            t)).idealModule)))).H1 →
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id
            t)).idealModule)))).H0 = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L) (W : T.Opens)
    (hWmax : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      (∀ (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id
            t)).idealModule)))).H1) → Set.range ⇑s ⊆ (W : Set T))
    (D : RelEffCartierDiv c r (W.ι ≫ t)) (D₀ : RelEffCartierDiv c g (W.ι ≫ t))
    (hD : D.I = D₀.I * (Dγ.pullbackAlong (W.ι ≫ t) (Category.comp_id _)).I) (hD₀U : D₀.SupportedIn
      U)
    (hDL : Nonempty (D.twistModule c ε ≅ (L.pullbackAlong (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ t)
      t)).L))
    {T' : Scheme.{u}} (t' : T' ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t'] (ψ :
      SchemeHomOver t' t)
    (D' : RelEffCartierDiv c r t') (D₀' : RelEffCartierDiv c g t')
    (hD' : D'.I = D₀'.I * (Dγ.pullbackAlong t' (Category.comp_id _)).I) (hD₀'U : D₀'.SupportedIn U)
    (hD'L : Nonempty (D'.twistModule c ε ≅ (L.pullbackAlong ψ).L))
    (h1' : ∀ (k : Type u) [Field k] (s' : Spec (CommRingCat.of k) ⟶ T')
      (𝒲 : (pullback (pullback.snd c t') s').TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t' s') (fibreModule c t' s'
          ((L.pullbackAlong ψ).L ⊗ (sectionTwist c ε t' r ⊗ (Dγ.pullbackAlong t' (Category.comp_id
            t')).idealModule)))).H1) :
    Set.range ⇑ψ.val ⊆ (W : Set T) ∧
      ∀ (φ : T' ⟶ W) (hφ : φ ≫ W.ι = ψ.val),
        D' = D.pullbackAlong φ (by rw [← Category.assoc, hφ]; exact ψ.property) := by
  subst hr
  have hB := (Dγ.pullbackAlong t (Category.comp_id _)).isInvertible_I_of_supportedIn U
    (hDγ.pullbackAlong _ _)
  have hB' := (Dγ.pullbackAlong t' (Category.comp_id _)).isInvertible_I_of_supportedIn U
    (hDγ.pullbackAlong _ _)
  have hi := (isInvertible_sectionIdeal_of_range_subset c ε U hεU t').pow (g + e)
  obtain ⟨j⟩ := nonempty_pullback_sectionTwist_iso_of_range_subset R c ε U hεU ψ (g + e)
  obtain ⟨i⟩ := SupportedChart.restrict ψ L Dγ hB hB' j
  constructor
  · rintro _ ⟨y, rfl⟩
    let s := T'.fromSpecResidueField y
    apply hWmax (T'.residueField y) (s ≫ ψ.val)
      (SupportedChart.descendVanishing ψ i s (h1' _ s))
    let z : Spec (CommRingCat.of (T'.residueField y)) := IsLocalRing.closedPoint _
    exact ⟨z, (Scheme.Hom.comp_apply s ψ.val z).trans
      (congrArg ψ.val (Scheme.fromSpecResidueField_apply (X := T') y z))⟩
  · intro φ hφ
    have hl := hL.pullback ψ
    have hm := (L.pullbackAlong ψ).isInvertible.tensor
      (hi.isInvertible_invModule.tensor hB'.isInvertible_module)
    obtain ⟨Z, _, _, _, unique⟩ := hsect t' _ hm
      (fun k _ s W => ⟨h1' k s W, hH0one t' _ hl k s W (h1' k s W)⟩)
      (hZfibγ t' _ hl)
    refine SupportedChart.compare U L Dγ hDγ W ψ φ hφ D D₀ hD hD₀U D' D₀' hD' hD₀'U
      hi hD'L ?_ (Z := Z) (unique g)
    intro p hd
    obtain ⟨a⟩ := RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback_of_supportedIn
      c ε U hεU p D hd
    exact ⟨a ≪≫ (Scheme.Modules.pullback (baseChangeSnd c p)).mapIso hDL.some⟩

end AlgebraicGeometry.RelPicard
