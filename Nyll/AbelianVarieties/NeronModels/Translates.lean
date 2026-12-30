/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.GluingDensity
public import Nyll.AbelianVarieties.NeronModels.QuasiFiniteGluing
public import Nyll.AbelianVarieties.NeronModels.SeparatedGluing
import Nyll.AbelianVarieties.NeronModels.Multiplication
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

/-! # Translation of smooth partial laws

The space of composable pairs projects étale to the translated pair.
A dense comparison with multiplication makes the other projection descend.
For enlargement we glue over the top base and use the closed graph to
extend the resulting product along the whole translated slice.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity
open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure (dense_of_forall_dense_fibre)
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (universallyOpen_m jA jA_fst jA_snd jA_fst_assoc jA_snd_assoc isPullback_jA)

universe u

namespace AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece

section
variable {B X S Y T : Scheme.{u}}

public theorem eq_of_comp_ι_eq [IsReduced X] (s : Y ⟶ S) [IsSeparated s]
    {f g : X ⟶ Y} (hs : f ≫ s = g ≫ s) (W : X.Opens) (hW : Dense (W : Set X))
    (h : W.ι ≫ f = W.ι ≫ g) : f = g := by
  have : IsDominant W.ι := ⟨show Dense (Set.range W.ι) by rwa [Scheme.Opens.range_ι]⟩
  exact ext_of_isDominant_of_isSeparated s hs _ h

/-- Pull a test map back through a restricted morphism. -/
theorem restrictTest (f : X ⟶ S) (U : S.Opens) (x : T ⟶ X) (u : T ⟶ U)
    (e : x ≫ f = u ≫ U.ι) :
    ∃ z : T ⟶ (f ⁻¹ᵁ U : X.Opens), z ≫ (f ⁻¹ᵁ U).ι = x ∧ z ≫ (f ∣_ U) = u :=
  let sq := (isPullback_morphismRestrict f U).flip
  ⟨sq.lift x u e, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩

/-- Extend a comparison on a dense open of a smooth étale chart to its open image. -/
theorem descend {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (s : T ⟶ Spec (.of A)) [Smooth s] (p : X ⟶ B) (y : Y ⟶ B) [IsSeparated y]
    (D : X.Opens) (d : (D : Scheme.{u}) ⟶ Y) (hd : d ≫ y = D.ι ≫ p)
    (dense : Dense (D : Set X)) (j : T ⟶ X) [Etale j] (g : T ⟶ Y)
    (hg : g ≫ y = j ≫ p) (O : T.Opens) (ho : Dense (O : Set T))
    (agree : ∀ {Z : Scheme.{u}} (i : Z ⟶ T) (x : Z ⟶ D), i ≫ j = x ≫ D.ι →
      Set.range i ⊆ (O : Set T) → i ≫ g = x ≫ d) :
    ∃ (V : X.Opens) (G : SchemeHomOver (V.ι ≫ p) y), Set.range j ⊆ (V : Set X) ∧
      ∀ {Z : Scheme.{u}} (k : Z ⟶ V) (x : Z ⟶ D), k ≫ V.ι = x ≫ D.ι →
        k ≫ G.val = x ≫ d := by
  let E := j ⁻¹ᵁ D
  have hov : E.ι ≫ g = (j ∣_ D) ≫ d := by
    have : IsReduced (E : Scheme.{u}) :=
      isReduced_of_smooth_of_isReduced (E.ι ≫ s)
    let W := E.ι ⁻¹ᵁ O
    refine eq_of_comp_ι_eq y ?_ W (ho.preimage E.ι.isOpenMap) ?_
    · rw [Category.assoc, hg, Category.assoc, hd, morphismRestrict_ι_assoc]
    · have eq := agree (W.ι ≫ E.ι) (W.ι ≫ (j ∣_ D))
        (by rw [Category.assoc, Category.assoc, morphismRestrict_ι])
        (by rintro _ ⟨z, rfl⟩; exact z.property)
      simpa only [Category.assoc] using eq
  have compare {Z : Scheme.{u}} (i : Z ⟶ T) (x : Z ⟶ D) (h : i ≫ j = x ≫ D.ι) :
      i ≫ g = x ≫ d := by
    obtain ⟨w, rfl, rfl⟩ := restrictTest j D i x h
    rw [Category.assoc, hov, Category.assoc]
  let V : X.Opens := ⟨Set.range j, j.isOpenMap.isOpen_range⟩
  let c := IsOpenImmersion.lift V.ι j (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)
  have hc : c ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : Etale (c ≫ V.ι) := by rw [hc]; infer_instance
  have : Etale c := Etale.of_comp c V.ι
  have : Surjective c := ⟨by
    rintro ⟨b, w, hw⟩
    exact ⟨w, Subtype.ext ((congrArg (fun f : T ⟶ X => f w) hc).trans hw)⟩⟩
  let l := pullback.fst c c
  let r := pullback.snd c c
  have same : l ≫ j = r ≫ j := by
    rw [← hc, pullback.condition_assoc]
  have cocycle : l ≫ g = r ≫ g := by
    have : IsReduced (pullback c c) :=
      isReduced_of_smooth_of_isReduced (l ≫ s)
    let W := (l ≫ j) ⁻¹ᵁ D
    refine eq_of_comp_ι_eq y ?_ W (dense.preimage (l ≫ j).isOpenMap) ?_
    · rw [Category.assoc, Category.assoc, hg, reassoc_of% same]
    · let x := (l ≫ j) ∣_ D
      have h : W.ι ≫ l ≫ j = x ≫ D.ι := (morphismRestrict_ι _ _).symm
      rw [← Category.assoc, ← Category.assoc, compare _ x (by rw [Category.assoc, h]),
        compare _ x (by rw [Category.assoc, ← same, h])]
  have glue : ∀ {Z : Scheme.{u}} (i k : Z ⟶ T), i ≫ c = k ≫ c → i ≫ g = k ≫ g := by
    intro Z i k h
    have e := congrArg (pullback.lift i k h ≫ ·) cocycle
    simpa only [l, r, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using e
  let G := EffectiveEpi.desc c g (fun i k h => glue i k h)
  have e : c ≫ G = g := EffectiveEpi.fac _ _ _
  have : Epi c := Flat.epi_of_flat_of_surjective _
  refine ⟨V, ⟨G, ?_⟩, Set.Subset.rfl, ?_⟩
  · rw [← cancel_epi c, reassoc_of% e, hg, reassoc_of% hc]
  · intro Z k x h
    have : Epi (pullback.fst k c) := Flat.epi_of_flat_of_surjective _
    change k ≫ G = _
    rw [← cancel_epi (pullback.fst k c), pullback.condition_assoc, e,
      ← Category.assoc (pullback.fst k c)]
    exact compare _ _ (by rw [← hc, ← pullback.condition_assoc, Category.assoc, h])

end

section
variable {R : Type u} [CommRing R] {Y T : Scheme.{u}} (y : Y ⟶ Spec (.of R))

/-- Fix the left coordinate while allowing its field of definition to vary. -/
@[expose] public def lamFst (c : T ⟶ Spec (.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    pullback y c ⟶ pullback y y :=
  pullback.map y c y y (𝟙 _) g (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, hg]) ≫ (pullbackSymmetry y y).hom

@[reassoc] public theorem lamFst_fst (c : T ⟶ Spec (.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    lamFst y c g hg ≫ pullback.fst y y = pullback.snd y c ≫ g := by
  rw [lamFst, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]

@[reassoc] public theorem lamFst_snd (c : T ⟶ Spec (.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    lamFst y c g hg ≫ pullback.snd y y = pullback.fst y c := by
  rw [lamFst, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst, Category.comp_id]

public theorem isPullback_lamFst (c : T ⟶ Spec (.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    IsPullback (pullback.snd y c) (lamFst y c g hg) g (pullback.fst y y) := by
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (lamFst_fst y c g hg) (IsPullback.of_hasPullback y y).flip
  rw [lamFst_snd, hg]
  exact IsPullback.of_hasPullback y c

/-- The map of spectra induced by the coefficient algebra. -/
public abbrev bS (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable (R' : Type u) [CommRing R'] [Algebra R R']

/-- The base change of the model to the extension ring. -/
public abbrev Y1 := pullback y (bS R R')
/-- Structure morphism of the base change. -/
public abbrev y1 := pullback.snd y (bS R R')
/-- Projection to the original model. -/
public abbrev p1 := pullback.fst y (bS R R')
/-- Relative square of the model after base change. -/
public abbrev P1 := pullback (y1 y R') (y1 y R')

/-- Forget coefficients on both entries at once. -/
@[expose] public def pi1 : P1 y R' ⟶ pullback y y :=
  pullback.lift (pullback.fst _ _ ≫ p1 y R') (pullback.snd _ _ ≫ p1 y R')
    (by rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition_assoc])

@[reassoc] public theorem pi1_fst :
    pi1 y R' ≫ pullback.fst y y = pullback.fst _ _ ≫ p1 y R' := pullback.lift_fst _ _ _

@[reassoc] public theorem pi1_snd :
    pi1 y R' ≫ pullback.snd y y = pullback.snd _ _ ≫ p1 y R' := pullback.lift_snd _ _ _

public theorem isPullback_pi1_fst :
    IsPullback (pi1 y R') (pullback.fst _ _) (pullback.fst y y) (p1 y R') :=
  coordinateSquare (IsPullback.of_hasPullback y (bS R R'))
    (IsPullback.of_hasPullback y y).flip (IsPullback.of_hasPullback _ _).flip
    (pi1_snd y R') (pi1_fst y R')

end

section
variable {R : Type u} [CommRing R] {Y A B : Scheme.{u}} (y : Y ⟶ Spec (.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

abbrev left := U.ι ≫ pullback.fst y y
abbrev right := U.ι ≫ pullback.snd y y

/-- Replace the first coordinate by an étale map before forgetting the old product. -/
theorem shift {R' : Type u} [CommRing R'] [Algebra R R'] (i : A ⟶ Y)
    (x : A ⟶ Y1 y R') [Etale x] (eq : (x ≫ p1 y R') ≫ y = i ≫ y) :
    ∃ j : pullback (left y U) i ⟶ P1 y R', Etale j ∧
      j ≫ pullback.fst _ _ = pullback.snd _ _ ≫ x ∧
      j ≫ pullback.snd _ _ ≫ p1 y R' = pullback.fst _ _ ≫ right y U := by
  let t := pullback.snd y (i ≫ y)
  let u := pullback.fst (left y U) i
  let v := pullback.snd (left y U) i
  let input := lamFst y (i ≫ y) i rfl
  let output := lamFst y (i ≫ y) (x ≫ p1 y R') eq
  let sq := isPullback_pi1_fst y R'
  let k := sq.lift output (t ≫ x) (by rw [lamFst_fst, Category.assoc])
  have k₁ : k ≫ pi1 y R' = output := sq.lift_fst _ _ _
  have k₂ : k ≫ pullback.fst _ _ = t ≫ x := sq.lift_snd _ _ _
  have cart : IsPullback k t (pullback.fst (y1 y R') (y1 y R')) x := by
    refine IsPullback.of_right ?_ k₂ sq
    rw [k₁]
    exact (isPullback_lamFst y _ _ eq).flip
  have : Etale k := MorphismProperty.of_isPullback (P := @Etale) cart.flip inferInstance
  have base : u ≫ left y U = v ≫ i := pullback.condition
  let f := pullback.lift (f := y) (g := i ≫ y) (u ≫ right y U) v (by
    rw [Category.assoc, right, Category.assoc, ← pullback.condition]
    simpa only [left, Category.assoc] using congrArg (· ≫ y) base)
  have comm : f ≫ input = u ≫ U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, lamFst_fst, pullback.lift_snd_assoc, ← base, Category.assoc]
    · rw [Category.assoc, lamFst_snd, pullback.lift_fst, Category.assoc]
  have cart' : IsPullback f u input U.ι := by
    refine IsPullback.of_right ?_ comm (isPullback_lamFst y (i ≫ y) i rfl)
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  have : IsOpenImmersion f :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) cart'.flip inferInstance
  refine ⟨f ≫ k, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, k₂, pullback.lift_snd_assoc]
  · rw [Category.assoc, ← pi1_snd, reassoc_of% k₁, lamFst_snd, pullback.lift_fst]

/-- On the same composable pairs, multiplication is open after any base change. -/
theorem productMap [Smooth y] [IsOpenImmersion (firstMultiplicationChart y U m)]
    (c : B ⟶ Spec (.of R)) (i : A ⟶ pullback y c) [IsOpenImmersion i] :
    ∃ g : pullback (left y U) (i ≫ pullback.fst y c) ⟶ pullback y c,
      IsOpenMap g ∧ g ≫ pullback.fst y c = pullback.fst _ _ ≫ m.val ∧
      g ≫ pullback.snd y c = pullback.snd _ _ ≫ i ≫ pullback.snd y c := by
  let p := pullback.fst y c
  let b := pullback.snd y c
  let sq := IsPullback.of_hasPullback (left y U) p
  let u := pullback.fst (left y U) p
  let v := pullback.snd (left y U) p
  let f := pullback.lift (f := left y U) (g := p)
    (pullback.fst (left y U) (i ≫ p)) (pullback.snd _ _ ≫ i)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have cart : IsPullback f (pullback.snd _ _) v i := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sq
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  have : IsOpenImmersion f :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) cart.flip inferInstance
  have e : m.val ≫ y = left y U ≫ y := m.property.trans (Category.assoc _ _ _).symm
  let g := pullback.lift (f := y) (g := c) (u ≫ m.val) (v ≫ b) (by
    rw [Category.assoc, e, ← Category.assoc, sq.w, Category.assoc, pullback.condition,
      Category.assoc])
  have cart' : IsPullback g u p m.val := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback y c).flip
    rw [pullback.lift_snd, e]
    exact (sq.paste_vert (IsPullback.of_hasPullback y c)).flip
  have : UniversallyOpen m.val := universallyOpen_m y U m
  have : UniversallyOpen g :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) cart'.flip inferInstance
  refine ⟨f ≫ g, (f ≫ g).isOpenMap, ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]

end

end AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece

namespace NeronModelInfra
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece

/-- Restrict translation to the open where the product exists and then
forget the étale base change. The resulting chart is still étale. -/
private theorem exists_etale_translation
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {Y T : Scheme.{u}} (y : Y ⟶ Spec (.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hΦ : IsOpenImmersion (firstMultiplicationChart y U m))
    (h : T ⟶ Spec (.of R')) [Etale h] (a : T ⟶ Y) (ha : a ≫ y = h ≫ bS R R') :
    let pairA := lamFst y (h ≫ bS R R') a ha
    let W := pairA ⁻¹ᵁ U
    let w := pairA ∣_ U
    let z := W.ι ≫ pullback.snd y (h ≫ bS R R')
    ∃ x : (W : Scheme.{u}) ⟶ Y1 y R', Etale x ∧
      x ≫ p1 y R' = w ≫ m.val ∧ x ≫ y1 y R' = z ≫ h := by
  intro pairA W w z
  let b := bS R R'
  let c := h ≫ b
  have w₁ : w ≫ left y U = z ≫ a := by
    rw [left, morphismRestrict_ι_assoc, lamFst_fst, Category.assoc]
  have product : (w ≫ m.val) ≫ y = z ≫ c := by
    rw [Category.assoc, m.property, ← Category.assoc U.ι, ← Category.assoc w]
    exact (congrArg (· ≫ y) w₁).trans ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) ha))
  let α := pullback.lift (w ≫ m.val) z product
  have cart : IsPullback α w pairA (firstMultiplicationChart y U m) := by
    have comm : α ≫ pairA = w ≫ firstMultiplicationChart y U m := by
      apply pullback.hom_ext
      · rw [Category.assoc, lamFst_fst, pullback.lift_snd_assoc,
          Category.assoc w, pullback.lift_fst]
        exact w₁.symm
      · rw [Category.assoc, lamFst_snd, pullback.lift_fst, Category.assoc, pullback.lift_snd]
    refine IsPullback.of_right ?_ comm (isPullback_lamFst y c a ha)
    rw [pullback.lift_snd, pullback.lift_fst]
    exact ((isPullback_morphismRestrict pairA U).paste_vert
      (isPullback_lamFst y c a ha).flip).flip
  have : IsOpenImmersion α := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    cart.flip hΦ
  let forget := pullback.lift (f := y) (g := b) (pullback.fst y c)
    (pullback.snd y c ≫ h) (by rw [pullback.condition, Category.assoc])
  have transition : IsPullback forget (pullback.snd y c) (pullback.snd y b) h := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback y b)
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback y c
  have : Etale forget := MorphismProperty.of_isPullback (P := @Etale) transition.flip inferInstance
  refine ⟨α ≫ forget, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, p1, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, y1, pullback.lift_snd, pullback.lift_snd_assoc]

open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement (DenseAlong)

/-- Descend the product with a translated first input to an open of the pair scheme. -/
public theorem exists_opens_forall_range_subset_of_comp_translation_eq_of_etale
    {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) [Smooth y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : DenseAlong (pullback.fst y y) U)
    (hΦ : IsOpenImmersion (firstMultiplicationChart y U m))
    (hassoc : PartialMulAssoc y U m)
    (R' : Type u) [CommRing R'] [Algebra R R']
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R')) [IsSeparated y']
    (ι : SchemeHomOver (y1 y R') y')
    (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R' R'']
    [Algebra.Etale R' R'']
    (a : Spec (CommRingCat.of R'') ⟶ Y)
    (ha : a ≫ y = bS R' R'' ≫ bS R R')
    (τ : pullback y (bS R' R'' ≫ bS R R') ⟶ Y1 y' R'')
    (hτ₁ : τ ≫ y1 y' R'' = pullback.snd y (bS R' R'' ≫ bS R R'))
    (hτ₂ : ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (bS R' R'' ≫ bS R R'))
        (w : T ⟶ (U : Scheme.{u})) (v : T ⟶ Y1 y R'),
      w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y (bS R' R'' ≫ bS R R') ≫ a →
      w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y (bS R' R'' ≫ bS R R') →
      v ≫ p1 y R' = w ≫ m.val →
      v ≫ y1 y R' = x ≫ pullback.snd y (bS R' R'' ≫ bS R R') ≫ bS R' R'' →
      x ≫ τ ≫ p1 y' R'' = v ≫ ι.val) :
    ∃ (V : (P1 y R').Opens)
      (G : SchemeHomOver (V.ι ≫ pullback.fst (y1 y R') (y1 y R') ≫ y1 y R') y'),
      (∀ {T : Scheme.{u}} (s : T ⟶ (V : Scheme.{u})) (w : T ⟶ (U : Scheme.{u}))
          (v : T ⟶ Y1 y R'),
        s ≫ V.ι ≫ pullback.fst (y1 y R') (y1 y R') ≫ p1 y R' = w ≫ U.ι ≫ pullback.fst y y →
        s ≫ V.ι ≫ pullback.snd (y1 y R') (y1 y R') ≫ p1 y R' = w ≫ U.ι ≫ pullback.snd y y →
        v ≫ p1 y R' = w ≫ m.val →
        v ≫ y1 y R' = s ≫ V.ι ≫ pullback.fst (y1 y R') (y1 y R') ≫ y1 y R' →
        s ≫ G.val = v ≫ ι.val) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R'')) (w₁ w₂ : T ⟶ (U : Scheme.{u}))
          (s : T ⟶ P1 y R'),
        w₁ ≫ U.ι ≫ pullback.fst y y = t ≫ a →
        w₂ ≫ U.ι ≫ pullback.fst y y = w₁ ≫ U.ι ≫ pullback.snd y y →
        s ≫ pullback.fst (y1 y R') (y1 y R') ≫ p1 y R' = w₁ ≫ m.val →
        s ≫ pullback.snd (y1 y R') (y1 y R') ≫ p1 y R' = w₂ ≫ U.ι ≫ pullback.snd y y →
        s ≫ pullback.fst (y1 y R') (y1 y R') ≫ y1 y R' = t ≫ bS R' R'' →
        Set.range s.base ⊆ (V : Set ↑(P1 y R'))) := by
  let b := bS R R'
  let h := bS R' R''
  let c := h ≫ b
  let pairA := lamFst y c a ha
  let W := pairA ⁻¹ᵁ U
  let w := pairA ∣_ U
  let z := W.ι ≫ pullback.snd y c
  let i := W.ι ≫ pullback.fst y c
  have w₁ : w ≫ left y U = z ≫ a := by
    rw [left, morphismRestrict_ι_assoc, lamFst_fst, Category.assoc]
  have w₂ : w ≫ right y U = i := by
    rw [right, morphismRestrict_ι_assoc, lamFst_snd]
  have base : i ≫ y = z ≫ c := by
    rw [show i = W.ι ≫ pullback.fst y c from rfl, Category.assoc, pullback.condition,
      show z = W.ι ≫ pullback.snd y c from rfl, Category.assoc]
  have product : (w ≫ m.val) ≫ y = z ≫ c := by
    rw [Category.assoc, m.property, ← Category.assoc U.ι, ← Category.assoc w]
    exact (congrArg (· ≫ y) w₁).trans ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) ha))
  have : Etale h := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
    infer_instance
  obtain ⟨x, hx, x₁, x₂⟩ := exists_etale_translation y U m hΦ h a ha
  change x ≫ p1 y R' = w ≫ m.val at x₁
  change x ≫ y1 y R' = z ≫ h at x₂
  obtain ⟨j, hj, j₁, j₂⟩ := shift y U i x (by rw [x₁, product, base])
  let u := pullback.snd (left y U) i
  let v := pullback.fst (left y U) i
  obtain ⟨g, openG, g₁, g₂⟩ := productMap y U m c W.ι
  have gbase : g ≫ pullback.snd y c = u ≫ z := g₂
  let f := g ≫ τ ≫ pullback.fst y' h
  let p := pullback.fst (y1 y R') (y1 y R') ≫ y1 y R'
  have jp : j ≫ p = u ≫ z ≫ h := by
    rw [show p = pullback.fst _ _ ≫ y1 y R' from rfl, reassoc_of% j₁, x₂]
  have hov : f ≫ y' = j ≫ p := by
    dsimp only [f]
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hτ₁,
      reassoc_of% gbase, jp]
  let D := pi1 y R' ⁻¹ᵁ U
  let r := pi1 y R' ∣_ U
  let d := pullback.lift (f := y) (g := b) (r ≫ m.val) (D.ι ≫ p) (by
    rw [Category.assoc, m.property, morphismRestrict_ι_assoc, pi1_fst_assoc,
      pullback.condition (f := y) (g := b)]
    simp only [Category.assoc, p, y1, b, D])
  have dense (X : Scheme.{u}) (l : X ⟶ pullback y y) {Z : Scheme.{u}} (q : X ⟶ Z)
      (t : Z ⟶ Y) (sq : IsPullback l q (pullback.fst y y) t) :
      Dense (l ⁻¹' (U : Set ↑(pullback y y))) :=
    dense_of_forall_dense_fibre q _ fun b =>
      dense_fibre_of_isPullback _ _ _ _ sq b _ (hU₁ _)
  have hd : Dense (D : Set ↑(P1 y R')) := dense _ _ _ _ (isPullback_pi1_fst y R')
  have hw : Dense (W : Set ↑(pullback y c)) := dense _ _ _ _ (isPullback_lamFst y c a ha).flip
  have : Smooth (u ≫ z) := by
    dsimp only [u, z, left]
    infer_instance
  have compare {Z : Scheme.{u}} (l : Z ⟶ pullback (left y U) i) (b₀ : Z ⟶ D)
      (eq : l ≫ j = b₀ ≫ D.ι) (mem : Set.range l ⊆ ((g ⁻¹ᵁ W) : Set ↑(pullback (left y U) i))) :
      l ≫ f = b₀ ≫ d ≫ ι.val := by
    let t := l ≫ u ≫ z
    let o := IsOpenImmersion.lift W.ι (l ≫ g)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨p, rfl⟩; exact mem ⟨p, rfl⟩)
    have ho : o ≫ W.ι = l ≫ g := IsOpenImmersion.lift_fac _ _ _
    have L : (l ≫ u ≫ w) ≫ left y U = t ≫ a := by
      simp only [Category.assoc, w₁, t]
    have R : (l ≫ u ≫ w) ≫ right y U = (l ≫ v) ≫ left y U := by
      simp only [Category.assoc, w₂, u, v, pullback.condition]
    have Q : (o ≫ w) ≫ left y U = t ≫ a := by
      rw [Category.assoc, w₁, show z = W.ι ≫ pullback.snd y c from rfl,
        Category.assoc, reassoc_of% ho, Category.assoc, reassoc_of% gbase]
      simp only [z, Category.assoc]
    have S : (o ≫ w) ≫ right y U = (l ≫ v) ≫ m.val := by
      rw [Category.assoc, w₂]
      change o ≫ W.ι ≫ pullback.fst y c = _
      rw [reassoc_of% ho, g₁, Category.assoc]
    have P : (b₀ ≫ r) ≫ left y U = (l ≫ u ≫ w) ≫ m.val := by
      change (b₀ ≫ r) ≫ U.ι ≫ pullback.fst y y = _
      rw [Category.assoc b₀, morphismRestrict_ι_assoc, pi1_fst,
        ← Category.assoc b₀, ← eq]
      simp only [Category.assoc, reassoc_of% j₁, x₁, u]
    have P' : (b₀ ≫ r) ≫ right y U = (l ≫ v) ≫ right y U := by
      rw [Category.assoc, right, morphismRestrict_ι_assoc, pi1_snd,
        ← Category.assoc b₀, ← eq, Category.assoc, j₂]
      simp only [Category.assoc, v]
    have baseL : (l ≫ u ≫ w) ≫ U.ι ≫ pullback.fst y y ≫ y = t ≫ c := by
      rw [← Category.assoc U.ι, ← Category.assoc, L, Category.assoc, ha]
    have baseR : (l ≫ v) ≫ U.ι ≫ pullback.fst y y ≫ y = t ≫ c := by
      rw [← Category.assoc U.ι, ← Category.assoc, ← R]
      rw [right, Category.assoc _ (U.ι ≫ _), Category.assoc U.ι, ← pullback.condition]
      exact baseL
    have baseP : (b₀ ≫ r) ≫ U.ι ≫ pullback.fst y y ≫ y = t ≫ c := by
      rw [← Category.assoc U.ι, ← Category.assoc, P, Category.assoc, m.property]
      exact baseL
    have baseQ : (o ≫ w) ≫ U.ι ≫ pullback.fst y y ≫ y = t ≫ c := by
      rw [← Category.assoc U.ι, ← Category.assoc, Q, Category.assoc, ha]
    have assoc := hassoc (t ≫ c) ⟨_, baseL⟩ ⟨_, baseR⟩ ⟨_, baseP⟩ ⟨_, baseQ⟩
      R P P' (Q.trans L.symm) S
    have τeq := hτ₂ (l ≫ g) (o ≫ w) (b₀ ≫ d)
      (by rw [← Category.assoc (l ≫ g), Category.assoc l, gbase]; exact Q)
      (by rw [Category.assoc l, g₁, ← Category.assoc l]; exact S)
      (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc]; exact assoc)
      (by rw [Category.assoc, pullback.lift_snd, ← Category.assoc b₀, ← eq,
            Category.assoc, jp, Category.assoc l, reassoc_of% gbase])
    simpa only [f, Category.assoc] using τeq
  obtain ⟨V, G, cover, compat⟩ := descend (u ≫ z) p y' D (d ≫ ι.val)
    (by rw [Category.assoc, ι.property, pullback.lift_snd]) hd j f hov (g ⁻¹ᵁ W)
    (hw.preimage openG) compare
  refine ⟨V, G, ?_, ?_⟩
  · intro T s w₀ v₀ e₁ e₂ e₃ e₄
    have e : (s ≫ V.ι) ≫ pi1 y R' = w₀ ≫ U.ι := by
      apply pullback.hom_ext
      · rw [Category.assoc, pi1_fst, Category.assoc, Category.assoc, e₁]
      · rw [Category.assoc, pi1_snd, Category.assoc, Category.assoc, e₂]
    obtain ⟨t, et, ew⟩ := restrictTest _ _ _ _ e
    have htv : t ≫ d = v₀ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% ew, e₃]
      · rw [Category.assoc, pullback.lift_snd, reassoc_of% et, e₄]
    rw [compat s t et.symm, ← Category.assoc, htv]
  · intro T t w₁' w₂' s e₁ e₂ e₃ e₄ e₅
    let a₀ := pullback.lift (f := y) (g := c) (w₁' ≫ right y U) t (by
      rw [Category.assoc, right, Category.assoc, ← pullback.condition, reassoc_of% e₁, ha])
    have e : a₀ ≫ pairA = w₁' ≫ U.ι := by
      apply pullback.hom_ext
      · rw [Category.assoc, lamFst_fst, pullback.lift_snd_assoc, Category.assoc, e₁]
      · rw [Category.assoc, lamFst_snd, pullback.lift_fst, Category.assoc]
    obtain ⟨z₀, ez, ew⟩ := restrictTest _ _ _ _ e
    have ez₁ : z₀ ≫ i = w₁' ≫ right y U := by
      rw [show i = W.ι ≫ pullback.fst y c from rfl, reassoc_of% ez, pullback.lift_fst]
    have ez₂ : z₀ ≫ z = t := by
      rw [show z = W.ι ≫ pullback.snd y c from rfl, reassoc_of% ez, pullback.lift_snd]
    let l := pullback.lift (f := left y U) (g := i) w₂' z₀ (e₂.trans ez₁.symm)
    have first : l ≫ j ≫ pullback.fst _ _ = s ≫ pullback.fst _ _ := by
      rw [j₁, pullback.lift_snd_assoc]
      apply pullback.hom_ext
      · rw [Category.assoc, x₁, reassoc_of% ew, Category.assoc, e₃]
      · rw [Category.assoc, x₂, reassoc_of% ez₂, Category.assoc, e₅]
    have pair : l ≫ j = s := by
      apply pullback.hom_ext
      · rw [Category.assoc, first]
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, j₂, pullback.lift_fst_assoc, Category.assoc, e₄]
        · rw [Category.assoc, ← pullback.condition, ← Category.assoc, Category.assoc l, first,
            Category.assoc, pullback.condition, Category.assoc s]
    rw [← pair]
    rintro _ ⟨q, rfl⟩
    exact cover ⟨l q, rfl⟩

end NeronModelInfra

namespace AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement

open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece
  (bS pi1 pi1_fst pi1_snd lamFst lamFst_fst lamFst_snd restrictTest)
open AbelianVarieties.NOSProofs.MultiplicationExtension.Extension (fibMax_fst_of_isPullback)
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (dense_Ub exists_lift_of_isClosedImmersion)

/-- An injective ring map takes the generic point back to the generic point. -/
public theorem specMap_apply_ne_closedPoint {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsDomain B]
    [IsLocalRing B] [Ring.DimensionLEOne B] (hA : IsLocalRing.maximalIdeal A ≠ ⊥) (f : A →+* B)
    (hf : Function.Injective f) (p : ↥(Spec (CommRingCat.of B)))
        (hp : p ≠ IsLocalRing.closedPoint B) :
    (Spec.map (CommRingCat.ofHom f)).base p ≠ IsLocalRing.closedPoint A := by
  intro mapsToClosed
  apply hp
  apply PrimeSpectrum.ext
  let q : PrimeSpectrum B := p
  apply IsLocalRing.eq_maximalIdeal
  apply Ideal.IsPrime.isMaximal q.isPrime
  intro zero
  have same : Ideal.comap f q.asIdeal = IsLocalRing.maximalIdeal A :=
    congrArg PrimeSpectrum.asIdeal mapsToClosed
  exact hA (same.symm.trans (by rw [zero, Ideal.comap_bot_of_injective f hf]))

/-- A partially defined associative law with both translations open and fibrewise dense. -/
public structure Strict {A : Type u} [CommRing A] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of A))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y) : Prop where
  hU₁ : DenseAlong (pullback.fst y y) U
  hU₂ : DenseAlong (pullback.snd y y) U
  hΦ : IsOpenImmersion (firstMultiplicationChart y U m)
  hΦ₁ : DenseAlong (pullback.fst y y) (Set.range (firstMultiplicationChart y U m))
  hΦ₂ : DenseAlong (pullback.snd y y) (Set.range (firstMultiplicationChart y U m))
  hΨ : IsOpenImmersion (secondMultiplicationChart y U m)
  hΨ₁ : DenseAlong (pullback.fst y y) (Set.range (secondMultiplicationChart y U m))
  hΨ₂ : DenseAlong (pullback.snd y y) (Set.range (secondMultiplicationChart y U m))
  hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of A))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val →
          p.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
          q.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val

/-- Data along a tower of two DVR extensions. The intermediate model may
already contain extra charts. -/
public structure Ctx : Type (u + 1) where
  R : Type u
  [cR : CommRing R]
  [domR : IsDomain R]
  [dvrR : IsDiscreteValuationRing R]
  Y : Scheme.{u}
  y : Y ⟶ Spec (.of R)
  [sm : Smooth y]
  [sep : IsSeparated y]
  [loft : LocallyOfFiniteType y]
  [qc : QuasiCompact y]
  U : (pullback y y).Opens
  m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y
  hS : Strict y U m
  hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U
  R' : Type u
  [cR' : CommRing R']
  [domR' : IsDomain R']
  [dvrR' : IsDiscreteValuationRing R']
  [alg' : Algebra R R']
  [ff' : Module.FaithfullyFlat R R']
  Y' : Scheme.{u}
  y' : Y' ⟶ Spec (.of R')
  [sm' : Smooth y']
  [sep' : IsSeparated y']
  [loft' : LocallyOfFiniteType y']
  [qc' : QuasiCompact y']
  ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y'
  [oi : IsOpenImmersion ι.val]
  hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.val.base
  hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.val.base
  U' : (pullback y' y').Opens
  m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'
  hS' : Strict y' U' m'
  hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.val = w.val ≫ U.ι ≫ pullback.fst y y → b.val = w.val ≫ U.ι ≫ pullback.snd y y →
        c.val = w.val ≫ m.val →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.val ≫ U'.ι ≫ pullback.fst y' y' =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) a).val ≫ ι.val ∧
        w'.val ≫ U'.ι ≫ pullback.snd y' y' =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) b).val ≫ ι.val ∧
        w'.val ≫ m'.val =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) c).val ≫ ι.val
  R'' : Type u
  [cR'' : CommRing R'']
  [domR'' : IsDomain R'']
  [dvrR'' : IsDiscreteValuationRing R'']
  [alg'' : Algebra R' R'']
  [ff'' : Module.FaithfullyFlat R' R'']
  [algR'' : Algebra R R'']
  [tower : IsScalarTower R R' R'']
  a : Spec (.of R'') ⟶ Y
  ha : a ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R R''))

attribute [local instance] Ctx.cR Ctx.domR Ctx.dvrR Ctx.sm Ctx.sep Ctx.loft Ctx.qc Ctx.cR'
  Ctx.domR' Ctx.dvrR' Ctx.alg' Ctx.ff' Ctx.sm' Ctx.sep' Ctx.loft' Ctx.qc' Ctx.oi Ctx.cR''
  Ctx.domR'' Ctx.dvrR'' Ctx.alg'' Ctx.ff'' Ctx.algR'' Ctx.tower

namespace Ctx

variable (C : Ctx.{u})

/-- Map of spectra from the intermediate level to the base. -/
public abbrev s' := bS C.R C.R'
/-- Map of spectra from the top level to the base. -/
public abbrev s'' := bS C.R C.R''
/-- Map from the top level to the intermediate level. -/
public abbrev t := bS C.R' C.R''

public theorem t_s' : C.t ≫ C.s' = C.s'' := by
  unfold t s' s'' bS
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- The original model over the intermediate ring. -/
public abbrev Y1 := pullback C.y C.s'
/-- The original model over the top ring. -/
public abbrev Y2 := pullback C.y C.s''
/-- The enlarged model after extension to the top ring. -/
public abbrev Yp := pullback C.y' C.t
/-- Structure morphism of the enlarged model over the top ring. -/
public abbrev yp := pullback.snd C.y' C.t
/-- Projection to the enlarged model at the intermediate level. -/
public abbrev π := pullback.fst C.y' C.t

/-- Compare the original model at the two levels of the tower. -/
@[expose] public def k₁ : C.Y2 ⟶ C.Y1 :=
  pullback.map C.y C.s'' C.y C.s' (𝟙 _) C.t (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, C.t_s'])

@[reassoc (attr := simp)] public theorem k₁_fst :
    C.k₁ ≫ pullback.fst C.y C.s' = pullback.fst C.y C.s'' := by
  rw [k₁, pullback.lift_fst, Category.comp_id]

@[reassoc (attr := simp)] public theorem k₁_snd :
    C.k₁ ≫ pullback.snd C.y C.s' = pullback.snd C.y C.s'' ≫ C.t :=
  pullback.lift_snd _ _ _

/-- Include the original model in the base change of the intermediate chart. -/
@[expose] public def k : C.Y2 ⟶ C.Yp :=
  pullback.lift (C.k₁ ≫ C.ι.val) (pullback.snd C.y C.s'')
    ((Category.assoc _ _ _).trans ((congrArg (C.k₁ ≫ ·) C.ι.property).trans C.k₁_snd))

@[reassoc (attr := simp)] public theorem k_π : C.k ≫ C.π = C.k₁ ≫ C.ι.val :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] public theorem k_yp : C.k ≫ C.yp = pullback.snd C.y C.s'' :=
  pullback.lift_snd _ _ _

theorem square : IsPullback C.k C.k₁ C.π C.ι.val := by
  refine IsPullback.of_right ?_ C.k_π (IsPullback.of_hasPullback C.y' C.t).flip
  rw [C.k_yp, C.ι.property]
  apply IsPullback.flip
  refine IsPullback.of_right ?_ C.k₁_snd (IsPullback.of_hasPullback C.y C.s')
  rw [C.t_s', C.k₁_fst]
  exact IsPullback.of_hasPullback _ _

public section
scoped instance isOpenImmersion_k : IsOpenImmersion C.k :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) C.square.flip C.oi
end

/-- View the section over the top of the tower. -/
@[expose] public def aa : Spec (.of C.R'') ⟶ C.Y2 :=
  (RelativeGroupLaw.baseChangePointOfBase C.s''
    (t' := 𝟙 _) (f := C.y) ⟨C.a, by rw [Category.id_comp]; exact C.ha⟩).val

@[reassoc (attr := simp)] public theorem aa_fst : C.aa ≫ pullback.fst C.y C.s'' = C.a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] public theorem aa_snd : C.aa ≫ pullback.snd C.y C.s'' = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The translating section in the enlarged model. -/
public abbrev ap := C.aa ≫ C.k
public theorem ap_yp : C.ap ≫ C.yp = 𝟙 _ := by simp only [ap, Category.assoc, k_yp, aa_snd]

/-- Comparison of the relative squares of the enlarged model. -/
public abbrev cc := pi1 C.y' C.R''
public theorem cc_fst : C.cc ≫ pullback.fst C.y' C.y' = pullback.fst C.yp C.yp ≫ C.π :=
  pi1_fst _ _
public theorem cc_snd : C.cc ≫ pullback.snd C.y' C.y' = pullback.snd C.yp C.yp ≫ C.π :=
  pi1_snd _ _

/-- The pulled-back multiplication domain. -/
public abbrev Up := C.cc ⁻¹ᵁ C.U'
/-- Pair a point with the translating section in the first coordinate. -/
public abbrev jAp := jA C.yp C.ap C.ap_yp
/-- The locus where translation by the section is defined. -/
public abbrev W₀ := C.jAp ⁻¹ᵁ C.Up

end Ctx

/-- A pair of charts glued along the locus of definition of translation. -/
public structure Glued (C : Ctx.{u}) : Type (u + 1) where
  mp : SchemeHomOver (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp) C.yp
  hmp : mp.val ≫ C.π = C.cc.resLE C.U' C.Up le_rfl ≫ C.m'.val
  hSp : Strict C.yp C.Up mp
  Y'' : Scheme.{u}
  y'' : Y'' ⟶ Spec (.of C.R'')
  [sm : Smooth y'']
  [sep : IsSeparated y'']
  [loft : LocallyOfFiniteType y'']
  [qc : QuasiCompact y'']
  jj : SchemeHomOver C.yp y''
  τ : SchemeHomOver C.yp y''
  [oij : IsOpenImmersion jj.val]
  [oiτ : IsOpenImmersion τ.val]
  cover : ∀ p : ↥Y'', p ∈ Set.range jj.val.base ∨ p ∈ Set.range τ.val.base
  hjjd : ∀ p : ↥Y'', (∀ p' : ↥Y'', p' ⤳ p → y''.base p' = y''.base p → p' = p) →
      p ∈ Set.range jj.val.base
  tr : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of C.R'')) (x : SchemeHomOver t C.yp)
      (w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp)),
    w.val ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = t ≫ C.ap →
      w.val ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = x.val →
    x.val ≫ τ.val = w.val ≫ mp.val ≫ jj.val
  U'' : (pullback y'' y'').Opens
  m'' : SchemeHomOver (U''.ι ≫ pullback.fst y'' y'' ≫ y'') y''
  hS'' : Strict y'' U'' m''
  hext'' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of C.R''))
      (w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp)),
    ∃ w' : SchemeHomOver t (U''.ι ≫ pullback.fst y'' y'' ≫ y''),
      w'.val ≫ U''.ι ≫ pullback.fst y'' y'' = w.val ≫ C.Up.ι ≫ pullback.fst C.yp C.yp ≫ jj.val ∧
      w'.val ≫ U''.ι ≫ pullback.snd y'' y'' = w.val ≫ C.Up.ι ≫ pullback.snd C.yp C.yp ≫ jj.val ∧
      w'.val ≫ m''.val = w.val ≫ mp.val ≫ jj.val

attribute [local instance] Glued.sm Glued.sep Glued.loft Glued.qc Glued.oij Glued.oiτ

namespace Ctx

variable (C : Ctx.{u})

/-- Glue after base change. The graph used for the separation criterion
also supplies the partial product on the union. -/
public theorem nonempty_glued : Nonempty (Glued C) := by
  let H := C.hS'
  obtain ⟨m, projects, d, e, l, l₁, l₂, r, r₁, r₂, assoc⟩ :=
    exists_lift_forall_dense_preimage_fibre_of_isPullback_of_forall_dense_preimage_fibre
      C.t C.y' C.U' C.m' H.hU₁ H.hU₂ H.hΦ H.hΦ₁ H.hΦ₂ H.hΨ H.hΨ₁ H.hΨ₂ H.hassoc
      C.yp C.π (IsPullback.of_hasPullback _ _) C.cc C.cc_fst C.cc_snd
  have law : Strict C.yp C.Up m := ⟨d, e, l, l₁, l₂, r, r₁, r₂, fun t => assoc t⟩
  obtain ⟨Z, i, closed, _, image, xy, xz, yz, _⟩ :=
    exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      C.yp C.Up m d e l l₁ l₂ r r₁ r₂ law.hassoc
  obtain ⟨X, x, j, k, smooth, sep, finite, compact, oj, ok, cover, maximal, _, sq, tr⟩ :=
    exists_isSeparated_isOpenImmersion_isPullback_glue_translate_of_isClosedImmersion_of_section
      C.yp C.Up m d l₁ i (by rw [image]; exact subset_closure) C.ap C.ap_yp
  obtain ⟨D, M, d', e', l', a, b, r', c, f, g, extendsLaw⟩ :=
    exists_opens_forall_dense_preimage_fibre_of_isPullback_glue_translate_of_section
      C.yp C.Up m d e l l₁ l₂ r r₁ r₂ law.hassoc i image C.ap C.ap_yp x j k cover sq
  exact ⟨{ mp := m, hmp := projects, hSp := law, Y'' := X, y'' := x, jj := j, τ := k,
           cover := cover, hjjd := maximal, tr := fun t => tr t, U'' := D, m'' := M,
           hS'' := ⟨d', e', l', a, b, r', c, f, fun t => g t⟩, hext'' := fun t => extendsLaw t }⟩

/-- Compare the graph upstairs to the one at the intermediate level.
The domain square is cartesian by restriction to an open. -/
theorem transport {T : Scheme.{u}} (t : T ⟶ Spec (.of C.R''))
    (w : SchemeHomOver (t ≫ C.s'') (C.U.ι ≫ pullback.fst C.y C.y ≫ C.y))
    (a b c : SchemeHomOver (t ≫ C.s'') C.y)
    (ha : a.val = w.val ≫ C.U.ι ≫ pullback.fst C.y C.y)
    (hb : b.val = w.val ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (hc : c.val = w.val ≫ C.m.val) :
    ∃ v : (T ⟶ (C.Up : Scheme.{u})),
      v ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = pullback.lift a.val t a.property ≫ C.k ∧
      v ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = pullback.lift b.val t b.property ≫ C.k ∧
      v ≫ C.cc.resLE C.U' C.Up le_rfl ≫ C.m'.val =
        pullback.lift c.val t c.property ≫ C.k ≫ C.π := by
  have base : t ≫ C.s'' = (t ≫ C.t) ≫ C.s' := by rw [Category.assoc, C.t_s']
  let down (x : SchemeHomOver (t ≫ C.s'') C.y) :
      SchemeHomOver ((t ≫ C.t) ≫ C.s') C.y := ⟨x.val, x.property.trans base⟩
  let up (x : SchemeHomOver (t ≫ C.s'') C.y) := pullback.lift x.val t x.property ≫ C.k
  have hov (x) : up x ≫ C.yp = t := by
    unfold up
    rw [Category.assoc, k_yp, pullback.lift_snd]
  have compat (x) : (RelativeGroupLaw.baseChangePointOfBase C.s' (down x)).val ≫ C.ι.val =
      up x ≫ C.π := by
    unfold up
    rw [Category.assoc, k_π, ← Category.assoc, RelativeGroupLaw.baseChangePointOfBase_coe]
    refine congrArg (· ≫ C.ι.val) (pullback.hom_ext ?_ ?_)
    · rw [pullback.lift_fst, Category.assoc (pullback.lift x.val t x.property),
         k₁_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, k₁_snd, pullback.lift_snd_assoc]
  obtain ⟨u, hu, hv, hm⟩ := C.hext (t ≫ C.t) ⟨w.val, w.property.trans base⟩
    (down a) (down b) (down c) ha hb hc
  let p := pullback.lift (f := C.yp) (g := C.yp) (up a) (up b) ((hov a).trans (hov b).symm)
  have eq : p ≫ C.cc = u.val ≫ C.U'.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, C.cc_fst, pullback.lift_fst_assoc, Category.assoc u.val, hu, compat]
    · rw [Category.assoc, C.cc_snd, pullback.lift_snd_assoc, Category.assoc u.val, hv, compat]
  obtain ⟨v, vp, -⟩ := restrictTest C.cc C.U' p u.val eq
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [reassoc_of% vp, pullback.lift_fst]
  · rw [reassoc_of% vp, pullback.lift_snd]
  · have agree : v ≫ C.cc.resLE C.U' C.Up le_rfl = u.val := by
      rw [← cancel_mono C.U'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, reassoc_of% vp, eq]
    rw [reassoc_of% agree, hm, compat]
    unfold up
    rw [Category.assoc]

theorem genericLift (z : C.Yp) (hz : C.yp z ≠ IsLocalRing.closedPoint C.R'') :
    z ∈ Set.range C.k := by
  rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback C.square]
  apply C.hgen
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  exact specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R') _
    (FaithfulSMul.algebraMap_injective C.R' C.R'') _ hz

/-- On the generic fibre it suffices to test the original translation,
without extending the domain on all pairs of the intermediate model. -/
public theorem mem_W₀_of_ne (z : C.Yp) (hz : C.yp z ≠ IsLocalRing.closedPoint C.R'') :
    z ∈ C.W₀ := by
  obtain ⟨x, rfl⟩ := C.genericLift z hz
  rw [← Scheme.Hom.comp_apply, C.k_yp] at hz
  let L := lamFst C.y C.s'' C.a C.ha
  let E := L ⁻¹ᵁ C.U
  have hx : x ∈ E := by
    apply C.hUK (L x)
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, lamFst_fst, Category.assoc, C.ha,
      Scheme.Hom.comp_apply]
    have composite : ∀ b, C.s'' b = C.s' (C.t b) := fun b =>
      congrArg (fun f : Spec (.of C.R'') ⟶ Spec (.of C.R) => f b) C.t_s'.symm
    rw [composite]
    apply specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R) _
      (FaithfulSMul.algebraMap_injective C.R C.R')
    exact specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R') _
      (FaithfulSMul.algebraMap_injective C.R' C.R'') _ hz
  let w := L ∣_ C.U
  let t := E.ι ≫ pullback.snd C.y C.s''
  have left : w ≫ C.U.ι ≫ pullback.fst C.y C.y = t ≫ C.a := by
    unfold w t
    rw [morphismRestrict_ι_assoc, lamFst_fst, Category.assoc]
  have base : w ≫ C.U.ι ≫ pullback.fst C.y C.y ≫ C.y = t ≫ C.s'' := by
    rw [← Category.assoc C.U.ι, ← Category.assoc, left, Category.assoc, C.ha]
  have ea : (t ≫ C.a) ≫ C.y = t ≫ C.s'' := by rw [Category.assoc, C.ha]
  have eb : (E.ι ≫ pullback.fst C.y C.s'') ≫ C.y = t ≫ C.s'' := by
    unfold t
    rw [Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨v, a, b, -⟩ := C.transport t ⟨w, base⟩ ⟨_, ea⟩ ⟨_, eb⟩
    ⟨w ≫ C.m.val, by rw [Category.assoc, C.m.property, base]⟩ left.symm
    (by
       change E.ι ≫ _ = w ≫ _ ≫ _
       unfold w
       rw [morphismRestrict_ι_assoc, lamFst_snd]) rfl
  have first : pullback.lift (t ≫ C.a) t ea = t ≫ C.aa := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd,
      Category.assoc, C.aa_fst, C.aa_snd, Category.comp_id]
  have second : pullback.lift (E.ι ≫ pullback.fst C.y C.s'') t eb = E.ι :=
    pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have eq : E.ι ≫ C.k ≫ C.jAp = v ≫ C.Up.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, jA_fst, k_yp_assoc, Category.assoc, a, first,
        Category.assoc]
      unfold t
      rw [Category.assoc]
    · rw [Category.assoc, Category.assoc, jA_snd, Category.comp_id, Category.assoc, b, second]
  change (E.ι ≫ C.k ≫ C.jAp) ⟨x, hx⟩ ∈ C.Up
  rw [eq]
  exact (v ⟨x, hx⟩).property

/-- On the open chart of translation we know the two inputs and the output. -/
theorem slice (G : Glued C) :
    ∃ u : (C.W₀ : Scheme.{u}) ⟶ G.U'',
      u ≫ G.U''.ι ≫ pullback.fst G.y'' G.y'' = C.W₀.ι ≫ C.yp ≫ C.ap ≫ G.jj.val ∧
      u ≫ G.U''.ι ≫ pullback.snd G.y'' G.y'' = C.W₀.ι ≫ G.jj.val ∧
      u ≫ G.m''.val = C.W₀.ι ≫ G.τ.val ∧
      C.W₀.ι ≫ G.τ.val = (C.jAp ∣_ C.Up) ≫ G.mp.val ≫ G.jj.val := by
  let t := C.W₀.ι ≫ C.yp
  let i := C.jAp ∣_ C.Up
  have left : i ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = t ≫ C.ap := by
    unfold i t
    rw [morphismRestrict_ι_assoc, jA_fst, Category.assoc]
  have right : i ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = C.W₀.ι := by
    unfold i
    rw [morphismRestrict_ι_assoc, jA_snd, Category.comp_id]
  let w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp) :=
    ⟨i, by rw [← Category.assoc C.Up.ι, ← Category.assoc, left,
      Category.assoc, C.ap_yp, Category.comp_id]⟩
  have tr := G.tr t ⟨C.W₀.ι, rfl⟩ w left right
  obtain ⟨u, a, b, c⟩ := G.hext'' t w
  refine ⟨u.val, a.trans ?_, b.trans ?_, c.trans tr.symm, tr⟩
  · change i ≫ C.Up.ι ≫ pullback.fst C.yp C.yp ≫ G.jj.val = _
    rw [← Category.assoc C.Up.ι, ← Category.assoc, left, Category.assoc]
    unfold t
    rw [Category.assoc]
  · change i ≫ C.Up.ι ≫ pullback.snd C.yp C.yp ≫ G.jj.val = _
    rw [← Category.assoc C.Up.ι, ← Category.assoc, right]

public theorem gen₂ (G : Glued C) (p : G.Y'') (hp : G.y'' p ≠ IsLocalRing.closedPoint C.R'') :
    p ∈ Set.range (C.k ≫ G.jj.val) := by
  have along (i : SchemeHomOver C.yp G.y'') (x : C.Yp) (h : i.val x = p) :
      C.yp x ≠ IsLocalRing.closedPoint C.R'' := by
    rw [← i.property, Scheme.Hom.comp_apply, h]
    exact hp
  have old : p ∈ Set.range G.jj.val := by
    rcases G.cover p with e | ⟨x, h⟩
    · exact e
    obtain ⟨_, _, _, _, tr⟩ := C.slice G
    let u : (C.W₀ : Scheme.{u}) := ⟨x, C.mem_W₀_of_ne x (along G.τ x h)⟩
    exact ⟨((C.jAp ∣_ C.Up) ≫ G.mp.val) u,
      (congrArg (fun f : (C.W₀ : Scheme.{u}) ⟶ G.Y'' => f u) tr.symm).trans h⟩
  obtain ⟨x, h⟩ := old
  obtain ⟨w, hw⟩ := C.genericLift x (along G.jj x h)
  exact ⟨w, (congrArg G.jj.val.base hw).trans h⟩

public theorem max₂ (G : Glued C) (p : G.Y'')
    (hp : ∀ q : G.Y'', q ⤳ p → G.y'' q = G.y'' p → q = p) :
    p ∈ Set.range (C.k ≫ G.jj.val) := by
  obtain ⟨z, rfl⟩ := G.hjjd p hp
  have hz : z ∈ Set.range C.k := by
    rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback C.square]
    apply C.hmax
    apply fibMax_fst_of_isPullback (IsPullback.of_hasPullback C.y' C.t) (ω := z)
    intro w specializes same
    have e := congrArg (fun f : C.Yp ⟶ Spec (.of C.R'') => f w = f z) G.jj.property
    exact G.jj.val.isOpenEmbedding.injective
      (hp _ (specializes.map G.jj.val.continuous) (e.mpr same))
  obtain ⟨u, h⟩ := hz
  exact ⟨u, congrArg G.jj.val.base h⟩

public theorem hext₂ (G : Glued C) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of C.R''))
    (w : SchemeHomOver (t' ≫ C.s'') (C.U.ι ≫ pullback.fst C.y C.y ≫ C.y))
    (a b c : SchemeHomOver (t' ≫ C.s'') C.y)
    (ha : a.val = w.val ≫ C.U.ι ≫ pullback.fst C.y C.y)
    (hb : b.val = w.val ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (hc : c.val = w.val ≫ C.m.val) :
    ∃ w' : SchemeHomOver t' (G.U''.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y''),
      w'.val ≫ G.U''.ι ≫ pullback.fst G.y'' G.y'' =
        pullback.lift a.val t' a.property ≫ C.k ≫ G.jj.val ∧
      w'.val ≫ G.U''.ι ≫ pullback.snd G.y'' G.y'' =
        pullback.lift b.val t' b.property ≫ C.k ≫ G.jj.val ∧
      w'.val ≫ G.m''.val = pullback.lift c.val t' c.property ≫ C.k ≫ G.jj.val := by
  obtain ⟨v, left, right, product⟩ := C.transport t' w a b c ha hb hc
  have hov : v ≫ C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp = t' := by
    rw [← Category.assoc C.Up.ι, ← Category.assoc, left, Category.assoc, C.k_yp, pullback.lift_snd]
  have mul : v ≫ G.mp.val = pullback.lift c.val t' c.property ≫ C.k := by
    apply pullback.hom_ext
    · rw [Category.assoc, G.hmp, Category.assoc]
      exact product
    · rw [Category.assoc, G.mp.property, hov, Category.assoc, k_yp, pullback.lift_snd]
  obtain ⟨u, l, r, m⟩ := G.hext'' t' ⟨v, hov⟩
  refine ⟨u, l.trans ?_, r.trans ?_, m.trans ?_⟩
  · change v ≫ _ ≫ _ ≫ _ = _
    rw [← Category.assoc C.Up.ι, ← Category.assoc, left, Category.assoc]
  · change v ≫ _ ≫ _ ≫ _ = _
    rw [← Category.assoc C.Up.ι, ← Category.assoc, right, Category.assoc]
  · change v ≫ _ ≫ _ = _
    rw [← Category.assoc, mul, Category.assoc]

end Ctx

/-- The open image of the first two coordinates of the closed graph
supports a product. It contains every pair admitting a continuous graph
lift on a dense open of a test scheme with extending third coordinate. -/
theorem completeGraph {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of A)) [Smooth x] [IsSeparated x]
    [LocallyOfFiniteType x] [QuasiCompact x] (U : (pullback x x).Opens)
    (m : SchemeHomOver (U.ι ≫ pullback.fst x x ≫ x) x) (h : Strict x U m)
    {T : Scheme.{u}} (s : T ⟶ tripleFiberProduct x) (W : T.Opens)
    (dense : Dense (W : Set T)) (u : (W : Scheme.{u}) ⟶ U)
    (eq : W.ι ≫ s = u ≫ multiplicationGraph x U m) :
    ∃ (D : (pullback x x).Opens) (le : U ≤ D)
      (M : SchemeHomOver (D.ι ≫ pullback.fst x x ≫ x) x),
      (pullback x x).homOfLE le ≫ M.val = m.val ∧
      Set.range (s ≫ firstSecondProjection x) ⊆ (D : Set ↥(pullback x x)) := by
  obtain ⟨Z, i, closed, _, image, openPair, _, _, _⟩ :=
    exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      x U m h.hU₁ h.hU₂ h.hΦ h.hΦ₁ h.hΦ₂ h.hΨ h.hΨ₁ h.hΨ₂ h.hassoc
  let p := i ≫ firstSecondProjection x
  have : IsOpenImmersion p := openPair
  let D := p.opensRange
  let j := p.isoOpensRange.inv
  have hj : j ≫ p = D.ι := Scheme.Hom.isoOpensRange_inv_comp p
  have : IsReduced (U : Scheme.{u}) :=
    isReduced_of_smooth_of_isReduced (U.ι ≫ pullback.fst x x ≫ x)
  obtain ⟨a, ha⟩ := exists_lift_of_isClosedImmersion (multiplicationGraph x U m) i
    (by rw [image]; exact subset_closure)
  have ap : a ≫ p = U.ι := by
    unfold p
    rw [reassoc_of% ha, pullback.lift_fst]
  have le : U ≤ D := by
    intro q hq
    exact ⟨a ⟨q, hq⟩, congrArg (fun f : (U : Scheme.{u}) ⟶ pullback x x => f ⟨q, hq⟩) ap⟩
  let last := pullback.snd (pullback.fst x x ≫ x) x
  refine ⟨D, le, ⟨j ≫ i ≫ last, ?_⟩, ?_, ?_⟩
  · unfold last
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc i,
      ← Category.assoc, hj]
  · have back : (pullback x x).homOfLE le ≫ j = a := by
      rw [← cancel_mono p, Category.assoc, hj, Scheme.homOfLE_ι, ap]
    change _ ≫ j ≫ i ≫ last = _
    unfold last
    rw [reassoc_of% back, reassoc_of% ha, pullback.lift_snd]
  · rintro _ ⟨t, rfl⟩
    have inside : s t ∈ Set.range i := by
      rw [image]
      have ht : s t ∈ closure (s '' (W : Set T)) :=
        image_closure_subset_closure_image s.continuous ⟨t, dense t, rfl⟩
      refine closure_mono ?_ ht
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨u ⟨w, hw⟩, congrArg (fun f : (W : Scheme.{u}) ⟶ tripleFiberProduct x =>
        f ⟨w, hw⟩) eq.symm⟩
    obtain ⟨z, hz⟩ := inside
    exact ⟨z, congrArg (firstSecondProjection x).base hz⟩

namespace Ctx

variable (C : Ctx.{u})

public theorem progress (G : Glued C) :
    ∃ (D : (pullback G.y'' G.y'').Opens) (hle : G.U'' ≤ D)
      (M : SchemeHomOver (D.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'') G.y''),
      (pullback G.y'' G.y'').homOfLE hle ≫ M.val = G.m''.val ∧
      ∀ (a₂ : Spec (CommRingCat.of C.R'') ⟶ C.Y2),
        a₂ ≫ pullback.fst C.y C.s'' = C.a → a₂ ≫ pullback.snd C.y C.s'' = 𝟙 _ →
        ∀ {T : Scheme.{u}} (b : T ⟶ C.Y2) (q : T ⟶ pullback G.y'' G.y''),
          q ≫ pullback.fst G.y'' G.y'' = b ≫ pullback.snd C.y C.s'' ≫ a₂ ≫ C.k ≫ G.jj.val →
          q ≫ pullback.snd G.y'' G.y'' = b ≫ C.k ≫ G.jj.val →
          Set.range q.base ⊆ (D : Set ↥(pullback G.y'' G.y'')) := by
  let r := pullback.lift (f := G.y'') (g := G.y'') (C.yp ≫ C.ap ≫ G.jj.val) G.jj.val
    (by simp only [Category.assoc, G.jj.property,
       C.k_yp, C.aa_snd, Category.comp_id])
  let s := pullback.lift (f := pullback.fst G.y'' G.y'' ≫ G.y'') (g := G.y'') r G.τ.val
    (by simp only [r, pullback.lift_fst_assoc, Category.assoc, G.jj.property, C.k_yp, C.aa_snd,
      Category.comp_id, G.τ.property])
  obtain ⟨u, left, right, value, _⟩ := C.slice G
  have eq : C.W₀.ι ≫ s = u ≫ multiplicationGraph G.y'' G.U'' G.m'' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc u, left]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc u, right]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, value]
  obtain ⟨D, le, M, agree, covers⟩ := completeGraph G.y'' G.U'' G.m'' G.hS'' s C.W₀
    (dense_Ub C.yp C.Up C.ap C.ap_yp G.hSp.hU₁) u eq
  refine ⟨D, le, M, agree, ?_⟩
  intro a h₁ h₂ T b q l d
  have same : a = C.aa :=
    pullback.hom_ext (h₁.trans C.aa_fst.symm) (h₂.trans C.aa_snd.symm)
  have factor : q = b ≫ C.k ≫ r := by
    apply pullback.hom_ext
    · rw [l, same, Category.assoc, Category.assoc, pullback.lift_fst, k_yp_assoc, ap,
        Category.assoc C.aa]
    · rw [d, Category.assoc, Category.assoc, pullback.lift_snd]
  rw [factor]
  rw [show s ≫ firstSecondProjection G.y'' = r from pullback.lift_fst _ _ _] at covers
  rintro _ ⟨z, rfl⟩
  exact covers ⟨C.k (b z), rfl⟩

end Ctx
end AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement
end
