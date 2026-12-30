/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Modules.Differentials.Bases
public import Nyll.SchemeTheory.Modules.Differentials.Frames
public import Nyll.SchemeTheory.Modules.Differentials.Pullback
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.Modules.Differentials.TopFormMaps
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Sections.AffineRestriction
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiSeparated.LocalizedRestriction
import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing

/-!
# Invariant top forms from normalized local frames

Fix a frame near the identity. On each affine chart, pull a frame back by
translation by the universal point and compare it with the fixed frame at
the identity. The coefficient is a unit on the chart. Rescaling makes this
coefficient one, a condition preserved by change of the affine test scheme.

Normalized frames agree on intersections. For the resulting global frame,
the same comparison applied to two successive translations and their product
shows that the translation multiplier is identically one.
-/

@[expose] public section

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

namespace AbelianVarieties.NOSProofs.InvariantTopForms

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian
open AlgebraicGeometry.Scheme.Modules (IsFrameOn pullbackLocalSection)
open AlgebraicGeometry.Scheme.Hom
  (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
   isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
   eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq)

universe u

noncomputable section

open Scheme.TwoAffineOpenCover (specMap specMap_algebraMap_eq_fromSpec_comp)
open Scheme.Modules (fromSpec_appLE_top)
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (res rO res_res res_smul map_le_refl isFrameOn_unit_smul isFrameOn_of_res)

section Affine

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  {X Y Z : Scheme.{u}}

theorem SectionTowers.of_comp_eq (f : X ⟶ Y) (q : Y ⟶ Spec (.of A))
    (p : X ⟶ Spec (.of A)) (comm : f ≫ q = p) (V : Y.Opens) (U : X.Opens)
    (h : U ≤ f ⁻¹ᵁ V) :
    let _ := q.sectionsAlgebra V
    let _ := p.sectionsAlgebra U
    let _ := (f.appLE V U h).hom.toAlgebra
    IsScalarTower A Γ(Y, V) Γ(X, U) := by
  intro _ _ _
  subst p
  exact IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (f.sectionsRingMap_comp q h).symm)

variable [Algebra A B]
  (q : Y ⟶ Spec (.of A)) (p : X ⟶ Spec (.of B)) (f : X ⟶ Y)
  (hf : f ≫ q = p ≫ specMap A B) (d : ℕ)

/-- The pullback morphism on top differentials compatible with affine coordinates. -/
noncomputable def differential :=
  (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
    q p f hf d).choose

/-- Pull a local top form back along the given morphism over the base map. -/
noncomputable def transport {V : Y.Opens} (s : Γ(q.topDifferentials d, V)) :
    Γ(p.topDifferentials d, f ⁻¹ᵁ V) :=
  (differential q p f hf d).app _ (pullbackLocalSection f s)

theorem transport_frame [SmoothOfRelativeDimension d q]
    (pb : IsPullback f p q (specMap A B)) {V : Y.Opens} {s : Γ(q.topDifferentials d, V)}
    (hs : IsFrameOn s V) : IsFrameOn (transport q p f pb.w d s) (f ⁻¹ᵁ V) := by
  have : IsIso (differential q p f pb.w d) :=
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
      q p f pb d _ (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
        q p f pb.w d).choose_spec
  exact (hs.pullbackLocalSection f).map_iso (asIso (differential q p f pb.w d))

theorem transport_scale {V : Y.Opens} (a : Γ(Y, V)) (s : Γ(q.topDifferentials d, V)) :
    transport q p f hf d (a • s) = f.app V a • transport q p f hf d s := by
  unfold transport
  rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul]

theorem transport_res {U V : Y.Opens} (i : U ≤ V) (s : Γ(q.topDifferentials d, V)) :
    transport q p f hf d (res _ i s) =
      res _ (f.preimage_mono i)
        (transport q p f hf d s) := by
  unfold transport res Scheme.Modules.LocalTrivialization.rM
  rw [SchemeTheory.DifferentialPullback.Locality.app_naturality,
    Scheme.Modules.map_homOfLE_pullbackLocalSection]

theorem transport_comp [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (r : Z ⟶ Spec (.of C)) (e : Z ⟶ X) (he : e ≫ p = r ≫ specMap B C)
    (l : Z ⟶ Y) (hl : l ≫ q = r ≫ specMap A C) (eq : e ≫ f = l)
    {V : Y.Opens} (s : Γ(q.topDifferentials d, V)) {W : Z.Opens}
    (j : W ≤ e ⁻¹ᵁ (f ⁻¹ᵁ V)) (k : W ≤ l ⁻¹ᵁ V) :
    res (r.topDifferentials d) j
      (transport p r e he d (transport q p f hf d s)) =
    res (r.topDifferentials d) k (transport q r l hl d s) := by
  subst l
  have chain : differential q r (e ≫ f) hl d =
      ((Scheme.Modules.pullbackComp e f).app (q.topDifferentials d)).inv ≫
        (Scheme.Modules.pullback e).map (differential q p f hf d) ≫ differential p r e he d :=
    eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq
      q p r f hf e he d _
      (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
        q p f hf d).choose_spec _
      (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
        p r e he d).choose_spec _
      (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
        q r (e ≫ f) hl d).choose_spec
  have nested :
      (((Scheme.Modules.pullbackComp e f).app (q.topDifferentials d)).inv).app
          ((e ≫ f) ⁻¹ᵁ V) (pullbackLocalSection (e ≫ f) s) =
        pullbackLocalSection e (pullbackLocalSection f s) :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.unit_app_comp_pullbackComp_inv e f (q.topDifferentials d) V) s
  unfold transport
  erw [chain, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply, nested]
  rw [Scheme.Modules.pullbackLocalSection_app]
  rfl

end Affine

section Comparison

variable {T X Y : Scheme.{u}} {M : X.Modules} {U V W : X.Opens}

/-- Two sections have the same value along a test map if they differ locally
by a scalar that restricts to one on the test scheme. -/
def Matches (σ : T ⟶ X) (M : X.Modules) {U V : X.Opens} (s : Γ(M, U)) (t : Γ(M, V)) :=
  ∃ (W : X.Opens) (i : W ≤ U) (j : W ≤ V) (h : ⊤ ≤ σ ⁻¹ᵁ W) (a : Γ(X, W)),
    res M i s = a • res M j t ∧ σ.appLE W ⊤ h a = 1

theorem app_congr {f g : X ⟶ Y} (eq : f = g) {D : Y.Opens} {A : X.Opens}
    (i : A ≤ f ⁻¹ᵁ D) (j : A ≤ g ⁻¹ᵁ D) : f.appLE D A i = g.appLE D A j := by
  subst g
  rfl

theorem eval_comp (σ : T ⟶ X) (f : X ⟶ Y) {N : Y.Opens}
    (i : U ≤ f ⁻¹ᵁ N) (j : ⊤ ≤ σ ⁻¹ᵁ U) (k : ⊤ ≤ (σ ≫ f) ⁻¹ᵁ N) (a : Γ(Y, N)) :
    σ.appLE U ⊤ j (f.appLE N U i a) = (σ ≫ f).appLE N ⊤ k a :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE σ f N U ⊤ i j) a

theorem eval_res (σ : T ⟶ X) (i : W ≤ U)
    (h : ⊤ ≤ σ ⁻¹ᵁ W) (k : ⊤ ≤ σ ⁻¹ᵁ U) (a : Γ(X, U)) :
    σ.appLE W ⊤ h (rO i a) = σ.appLE U ⊤ k a := by
  change (X.presheaf.map (homOfLE i).op ≫ σ.appLE W ⊤ h) a = _
  rw [Scheme.Hom.map_appLE]

theorem ratio {s : Γ(M, U)} {t : Γ(M, V)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t V) (i : W ≤ U) (j : W ≤ V) :
    ∃ a : Γ(X, W), IsUnit a ∧ res M i s = a • res M j t := by
  obtain ⟨a, ha, e⟩ := ((ht.map (homOfLE j)).mono j).exists_isUnit_smul_eq
    ((hs.map (homOfLE i)).mono i) le_rfl le_rfl
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply] at e
  exact ⟨a, ha, e.symm⟩

variable {σ : T ⟶ X} {s : Γ(M, U)} {t : Γ(M, V)} {z : Γ(M, W)}

theorem Matches.restrict (h : Matches σ M s t) {A : X.Opens}
    (i : A ≤ U) (j : ⊤ ≤ σ ⁻¹ᵁ A) : Matches σ M (res M i s) t := by
  obtain ⟨B, b, c, k, a, e, v⟩ := h
  have l : ⊤ ≤ σ ⁻¹ᵁ (B ⊓ A) := fun _ hx => ⟨k hx, j hx⟩
  refine ⟨B ⊓ A, inf_le_right, inf_le_left.trans c, l, rO inf_le_left a,
    ?_, (eval_res σ _ l k a).trans v⟩
  have eq := congrArg (res M (inf_le_left : B ⊓ A ≤ B)) e
  rw [res_smul, res_res, res_res] at eq
  rw [res_res]
  exact eq

theorem Matches.extend (i : V ≤ U) (h : Matches σ M (res M i s) z) :
    Matches σ M s z := by
  obtain ⟨B, b, c, k, a, e, v⟩ := h
  rw [res_res] at e
  exact ⟨B, b.trans i, c, k, a, e, v⟩

theorem Matches.coeff (hs : Matches σ M s z) (ht : Matches σ M t z)
    (hz : IsFrameOn z W) {A : X.Opens} (i : A ≤ U) (j : A ≤ V)
    (k : ⊤ ≤ σ ⁻¹ᵁ A) (a : Γ(X, A)) (eq : res M i s = a • res M j t) :
    σ.appLE A ⊤ k a = 1 := by
  obtain ⟨B, b, c, l, x, ex, vx⟩ := hs
  obtain ⟨C, p, q, m, y, ey, vy⟩ := ht
  let D := A ⊓ (B ⊓ C)
  have hD : ⊤ ≤ σ ⁻¹ᵁ D := fun _ hx => ⟨k hx, l hx, m hx⟩
  have u : D ≤ A := inf_le_left
  have v : D ≤ B := inf_le_right.trans inf_le_left
  have w : D ≤ C := inf_le_right.trans inf_le_right
  have e := congrArg (res M u) eq
  have f := congrArg (res M v) ex
  have g := congrArg (res M w) ey
  simp only [res_smul, res_res] at e f g
  have key : rO v x = rO u a * rO w y := by
    apply (hz.bijective (v.trans c) (v.trans c)).injective
    change rO v x • res M (v.trans c) z = (rO u a * rO w y) • res M (v.trans c) z
    rw [← f, e, g, mul_smul]
  have r := congrArg (fun a => σ.appLE D ⊤ hD a) key
  rw [map_mul, eval_res σ v hD l, eval_res σ u hD k, eval_res σ w hD m, vx, vy, mul_one] at r
  exact r.symm

end Comparison

section ChangeBase

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  {X Y Z : Scheme.{u}} (q : Y ⟶ Spec (.of A)) (p : X ⟶ Spec (.of B))
  (r : Z ⟶ Spec (.of C)) (e : Z ⟶ X) (he : e ≫ p = r ≫ specMap B C)
  (f g : X ⟶ Y) (hf : f ≫ q = p ≫ specMap A B) (hg : g ≫ q = p ≫ specMap A B)
  (m n : Z ⟶ Y) (hm : m ≫ q = r ≫ specMap A C) (hn : n ≫ q = r ≫ specMap A C)
  (em : e ≫ f = m) (en : e ≫ g = n) (d : ℕ) {U V : Y.Opens}
  (s : Γ(q.topDifferentials d, U)) (t : Γ(q.topDifferentials d, V))

include he em en in
theorem change_ratio {W : X.Opens} (i : W ≤ f ⁻¹ᵁ U) (j : W ≤ g ⁻¹ᵁ V)
    (a : Γ(X, W))
    (eq : res _ i (transport q p f hf d s) = a • res _ j (transport q p g hg d t))
    (u : e ⁻¹ᵁ W ≤ m ⁻¹ᵁ U) (v : e ⁻¹ᵁ W ≤ n ⁻¹ᵁ V) :
    res _ u (transport q r m hm d s) = e.app W a • res _ v (transport q r n hn d t) := by
  have z := congrArg (transport p r e he d (V := W)) eq
  rw [transport_scale, transport_res, transport_res,
    transport_comp q p f hf d r e he m hm em s _ u,
    transport_comp q p g hg d r e he n hn en t _ v] at z
  exact z

include he em en in
theorem change_matches {S T : Scheme.{u}} (σ : S ⟶ X) (τ : T ⟶ Z)
    (b : T ⟶ S) (comm : τ ≫ e = b ≫ σ)
    (h : Matches σ _ (transport q p f hf d s) (transport q p g hg d t)) :
    Matches τ _ (transport q r m hm d s) (transport q r n hn d t) := by
  obtain ⟨W, i, j, k, a, eq, val⟩ := h
  have u : e ⁻¹ᵁ W ≤ m ⁻¹ᵁ U := by rw [← em]; exact e.preimage_mono i
  have v : e ⁻¹ᵁ W ≤ n ⁻¹ᵁ V := by rw [← en]; exact e.preimage_mono j
  have l : ⊤ ≤ (τ ≫ e) ⁻¹ᵁ W := by rw [comm]; exact fun x _ => k (show b x ∈ ⊤ from trivial)
  refine ⟨_, u, v, l, _, change_ratio q p r e he f g hf hg m n hm hn em en d s t i j a eq u v,
    ?_⟩
  have h' : τ.appLE (e ⁻¹ᵁ W) ⊤ l (e.app W a) = (τ ≫ e).appLE W ⊤ l a :=
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE τ e W ⊤ l) a).symm
  rw [h']
  have l' : ⊤ ≤ (b ≫ σ) ⁻¹ᵁ W := fun x _ => k (show b x ∈ ⊤ from trivial)
  have eq' := app_congr comm l l'
  rw [eq', ← eval_comp b σ k le_top l', val, map_one]

end ChangeBase

namespace TranslationForms

variable {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (.of K))
  (LG : RelativeGroupLaw K g)

/-- Multiplication on the fibre product of the group with itself. -/
noncomputable abbrev mulMap : pullback g g ⟶ G :=
  (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
    ⟨pullback.snd g g, pullback.condition.symm⟩).val

theorem mulMap_comp : mulMap g LG ≫ g = pullback.fst g g ≫ g :=
  (LG.mul _ ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩).property

theorem comp_mulMap_eq {Z : Scheme.{u}} (t : Z ⟶ Spec (.of K)) (ψ : Z ⟶ pullback g g)
    (x y : SchemeHomOver t g) (hx : ψ ≫ pullback.fst g g = x.val) (hy : ψ ≫ pullback.snd g g =
      y.val) :
    ψ ≫ mulMap g LG = (LG.mul t x y).val := by
  have square : ψ ≫ pullback.fst g g ≫ g = t :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hx).trans x.property)
  refine congrArg Subtype.val ((LG.mul_natural _ t ψ square
    ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩).trans ?_)
  exact congrArg₂ (LG.mul t) (Subtype.ext hx) (Subtype.ext hy)

variable (B : Type u) [CommRing B] [Algebra K B]

/-- Base change of the group to the test algebra. -/
noncomputable abbrev Space := pullback (specMap K B) g
/-- Structure morphism of the group after base change. -/
noncomputable abbrev proj : Space g B ⟶ Spec (.of B) := pullback.fst _ _
/-- Projection from the base change to the original group. -/
noncomputable abbrev second : Space g B ⟶ G := pullback.snd _ _

theorem cartesian : IsPullback (second g B) (proj g B) g (specMap K B) :=
  (IsPullback.of_hasPullback _ _).flip

/-- Identity section after base change. -/
noncomputable abbrev origin : Spec (.of B) ⟶ Space g B :=
  pullback.lift (𝟙 _) (LG.one (specMap K B)).val
    ((Category.id_comp (specMap K B)).trans (LG.one (specMap K B)).property.symm)

variable {B}

/-- Left translation by a test point followed by projection to the group. -/
noncomputable def translate (a : SchemeHomOver (specMap K B) g) : Space g B ⟶ G :=
  (LG.mul (proj g B ≫ specMap K B)
    ⟨proj g B ≫ a.val, by rw [Category.assoc, a.property]⟩
    ⟨second g B, (cartesian g B).w⟩).val

theorem translate_pb (a : SchemeHomOver (specMap K B) g) :
    IsPullback (translate g LG a) (proj g B) g (specMap K B) := by
  obtain ⟨e, h, k⟩ := LG.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul (specMap K B) a
  refine (cartesian g B).of_iso e.symm (.refl _) (.refl _) (.refl _) ?_ ?_
    (by rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp])
    (by rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp])
  · change second g B ≫ 𝟙 _ = e.inv ≫ translate g LG a
    change e.hom ≫ second g B = translate g LG a at k
    rw [← k, Iso.inv_hom_id_assoc, Category.comp_id]
  · change proj g B ≫ 𝟙 _ = e.inv ≫ proj g B
    exact (Category.comp_id _).trans
      ((Iso.inv_hom_id_assoc e _).symm.trans (congrArg (e.inv ≫ ·) h))

theorem origin_translate (a : SchemeHomOver (specMap K B) g) :
    origin g LG B ≫ translate g LG a = a.val := by
  have h : origin g LG B ≫ proj g B ≫ specMap K B = specMap K B := by
    rw [← Category.assoc, show origin g LG B ≫ proj g B = 𝟙 _ from pullback.lift_fst _ _ _,
      Category.id_comp]
  refine congrArg Subtype.val ((LG.mul_natural _ _ _ h
    ⟨proj g B ≫ a.val, by rw [Category.assoc, a.property]⟩
    ⟨second g B, (cartesian g B).w⟩).trans
    ((congrArg₂ (LG.mul _) ?_ ?_).trans (LG.mul_one _ a)))
  · apply Subtype.ext
    change origin g LG B ≫ proj g B ≫ a.val = _
    rw [← Category.assoc, show origin g LG B ≫ proj g B = 𝟙 _ from pullback.lift_fst _ _ _,
      Category.id_comp]
  · exact Subtype.ext (pullback.lift_snd _ _ _)

theorem translate_natural {C : Type u} [CommRing C] [Algebra K C]
    (v : Spec (.of C) ⟶ Spec (.of B)) (a : SchemeHomOver (specMap K B) g)
    (b : SchemeHomOver (specMap K C) g) (av : v ≫ a.val = b.val)
    (h : Space g C ⟶ Space g B) (hp : h ≫ proj g B = proj g C ≫ v)
    (hs : h ≫ second g B = second g C) :
    h ≫ translate g LG a = translate g LG b := by
  have eq : h ≫ proj g B ≫ specMap K B = proj g C ≫ specMap K C := by
    rw [← (cartesian g B).w, ← Category.assoc, hs, (cartesian g C).w]
  refine congrArg Subtype.val ((LG.mul_natural _ _ _ eq
    ⟨proj g B ≫ a.val, by rw [Category.assoc, a.property]⟩
    ⟨second g B, (cartesian g B).w⟩).trans
    (congrArg₂ (LG.mul _) ?_ ?_))
  · apply Subtype.ext
    change h ≫ proj g B ≫ a.val = proj g C ≫ b.val
    rw [← Category.assoc, hp, Category.assoc, av]
  · exact Subtype.ext hs

variable (d : ℕ) {E U V : G.Opens} (z : Γ(g.topDifferentials d, E))

/-- At a point over an affine test scheme, translate the local form to the
identity and compare it there with the fixed generator. -/
def NormalAt (a : SchemeHomOver (specMap K B) g) (s : Γ(g.topDifferentials d, U)) :=
  Matches (origin g LG B) ((proj g B).topDifferentials d)
    (transport g (proj g B) _ (translate_pb g LG a).w d s)
    (transport g (proj g B) _ (cartesian g B).w d z)

theorem normal_at_point {s : Γ(g.topDifferentials d, U)} (hu : IsAffineOpen U)
    (normal : let _ := g.sectionsAlgebra U
              NormalAt g LG d z (B := Γ(G, U))
                ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩ s)
    (b : SchemeHomOver (specMap K B) g) (hb : ⊤ ≤ b.val ⁻¹ᵁ U) :
    NormalAt g LG d z b s := by
  let _ := g.sectionsAlgebra U
  let a : SchemeHomOver (specMap K Γ(G, U)) g :=
    ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩
  have inside : Set.range b.val.base ⊆ Set.range hu.fromSpec.base := by
    rw [hu.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact hb (show x ∈ ⊤ from trivial)
  obtain ⟨c, hc⟩ := Spec.map_surjective (IsOpenImmersion.lift hu.fromSpec b.val inside)
  let _ := c.hom.toAlgebra
  let v := specMap Γ(G, U) B
  have av : v ≫ a.val = b.val := by
    change Spec.map c ≫ hu.fromSpec = _
    rw [hc, IsOpenImmersion.lift_fac]
  have over : v ≫ specMap K Γ(G, U) = specMap K B := by
    rw [← a.property, ← Category.assoc, av, b.property]
  have : IsScalarTower K Γ(G, U) B := by
    apply IsScalarTower.of_algebraMap_eq'
    have eq : CommRingCat.ofHom (algebraMap K B) =
        CommRingCat.ofHom (algebraMap K Γ(G, U)) ≫ c := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      exact over.symm
    exact congrArg CommRingCat.Hom.hom eq
  let h : Space g B ⟶ Space g Γ(G, U) :=
    pullback.lift (proj g B ≫ v) (second g B)
      (by rw [Category.assoc, over, (cartesian g B).w])
  have hp : h ≫ proj g Γ(G, U) = proj g B ≫ v := pullback.lift_fst _ _ _
  have hs : h ≫ second g Γ(G, U) = second g B := pullback.lift_snd _ _ _
  have comm : origin g LG B ≫ h = v ≫ origin g LG Γ(G, U) := by
    apply pullback.hom_ext
    · simp only [origin, h, proj, Category.assoc, pullback.lift_fst, Category.comp_id,
        pullback.lift_fst_assoc, Category.id_comp]
    · change (origin g LG B ≫ h) ≫ second g Γ(G, U) =
        (v ≫ origin g LG Γ(G, U)) ≫ second g Γ(G, U)
      rw [Category.assoc, Category.assoc, hs]
      unfold origin second
      rw [pullback.lift_snd, pullback.lift_snd]
      exact congrArg Subtype.val (LG.one_natural _ _ _ over).symm
  exact change_matches g _ _ h hp _ _ (translate_pb g LG a).w (cartesian g _).w
    _ _ (translate_pb g LG b).w (cartesian g _).w
    (translate_natural g LG v a b av h hp hs) hs d s z _ _ v comm normal

theorem normal_restrict {s : Γ(g.topDifferentials d, U)}
    {a : SchemeHomOver (specMap K B) g} (h : NormalAt g LG d z a s) (i : V ≤ U)
    (j : ⊤ ≤ a.val ⁻¹ᵁ V) :
    NormalAt g LG d z a (res _ i s) := by
  have k : ⊤ ≤ (origin g LG B ≫ translate g LG a) ⁻¹ᵁ V := by
    rw [origin_translate]; exact j
  unfold NormalAt
  rw [transport_res]
  exact Matches.restrict h _ k

theorem normal_extend {s : Γ(g.topDifferentials d, U)}
    {a : SchemeHomOver (specMap K B) g} (i : V ≤ U)
    (h : NormalAt g LG d z a (res _ i s)) : NormalAt g LG d z a s := by
  unfold NormalAt at h
  rw [transport_res] at h
  exact Matches.extend _ h

variable [SmoothOfRelativeDimension d g]

/-- The universal point of an affine open determines a regular unit. Its
inverse rescales any local frame to a normalized one. -/
theorem normal_chart (hz : IsFrameOn z E)
    (unit : ⊤ ≤ (LG.one (𝟙 _)).val ⁻¹ᵁ E) (hu : IsAffineOpen U)
    {s : Γ(g.topDifferentials d, U)} (hs : IsFrameOn s U) :
    ∃ t : Γ(g.topDifferentials d, U), IsFrameOn t U ∧
      let _ := g.sectionsAlgebra U
      NormalAt g LG d z (B := Γ(G, U))
                ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩ t := by
  let _ := g.sectionsAlgebra U
  let R : CommRingCat.{u} := Γ(G, U)
  let a : SchemeHomOver (specMap K R) g :=
    ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩
  let σ := origin g LG R
  let m := translate g LG a
  let O := m ⁻¹ᵁ U ⊓ second g R ⁻¹ᵁ E
  have k : ⊤ ≤ σ ⁻¹ᵁ O := by
    have l : ⊤ ≤ (σ ≫ m) ⁻¹ᵁ U := by
      rw [show σ ≫ m = hu.fromSpec from origin_translate g LG a]
      exact hu.fromSpec_preimage_self.ge
    have r : ⊤ ≤ (σ ≫ second g R) ⁻¹ᵁ E := by
      have e : σ ≫ second g R = specMap K R ≫ (LG.one (𝟙 _)).val :=
        (pullback.lift_snd _ _ _).trans
          (congrArg Subtype.val (LG.one_natural _ _ _ (Category.comp_id (specMap K R)))).symm
      rw [e]
      exact fun x _ => unit (show specMap K R x ∈ ⊤ from trivial)
    exact fun _ hx => ⟨l hx, r hx⟩
  obtain ⟨c, hc, eq⟩ := ratio
    (transport_frame g _ _ d (translate_pb g LG a) hs)
    (transport_frame g _ _ d (cartesian g R) hz)
    (inf_le_left : O ≤ m ⁻¹ᵁ U) inf_le_right
  let v := (σ.appLE O ⊤ k) c
  have hv : IsUnit v := hc.map (σ.appLE O ⊤ k).hom
  let e := Scheme.ΓSpecIso Γ(G, U)
  let b := e.hom (↑(hv.unit⁻¹) : Γ(Spec R, ⊤))
  have hb : IsUnit b := (hv.unit⁻¹).isUnit.map e.hom.hom
  refine ⟨b • s, isFrameOn_unit_smul hs _ hb, O, inf_le_left, inf_le_right, k,
    m.appLE U O inf_le_left b * c, ?_, ?_⟩
  · rw [transport_scale, res_smul, eq, mul_smul] ; rfl
  · have l : ⊤ ≤ (σ ≫ m) ⁻¹ᵁ U := fun _ hx => (k hx).1
    have val : (σ ≫ m).appLE U ⊤ l = e.inv := by
      refine Eq.trans ?_ (fromSpec_appLE_top _ hu)
      exact app_congr (origin_translate g LG a) l hu.fromSpec_preimage_self.ge
    rw [map_mul, eval_comp σ m _ k l, val]
    change e.inv (e.hom _) * v = 1
    rw [← CategoryTheory.comp_apply, Iso.hom_inv_id, CategoryTheory.id_apply]
    exact hv.unit.inv_val

theorem unique_at_chart (hz : IsFrameOn z E)
    (hu : IsAffineOpen U) {s t : Γ(g.topDifferentials d, U)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t U)
    (ns : let _ := g.sectionsAlgebra U
          NormalAt g LG d z (B := Γ(G, U))
                ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩ s)
    (nt : let _ := g.sectionsAlgebra U
          NormalAt g LG d z (B := Γ(G, U))
                ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩ t) : s = t := by
  let _ := g.sectionsAlgebra U
  let a : SchemeHomOver (specMap K Γ(G, U)) g :=
    ⟨hu.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hu).symm⟩
  let m := translate g LG a
  let σ := origin g LG Γ(G, U)
  obtain ⟨c, _, eq⟩ := ratio hs ht le_rfl le_rfl
  change (g.topDifferentials d).presheaf.map (homOfLE le_rfl).op s =
    c • (g.topDifferentials d).presheaf.map (homOfLE le_rfl).op t at eq
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply] at eq
  have landing : ⊤ ≤ (σ ≫ m) ⁻¹ᵁ U := by
    rw [show σ ≫ m = hu.fromSpec from origin_translate g LG a]
    exact hu.fromSpec_preimage_self.ge
  have e : σ.appLE (m ⁻¹ᵁ U) ⊤ landing (m.app U c) = 1 := by
    apply Matches.coeff ns nt (transport_frame g _ _ d (cartesian g _) hz)
      le_rfl le_rfl landing _
    rw [eq, transport_scale, res_smul]
    exact congrArg (· • res _ le_rfl (transport g _ _ (translate_pb g LG a).w d t))
      (Stacks.AlgebraicGeometry.QcqsLocalizedRestriction.resRing_self
        (A := m ⁻¹ᵁ U) (m.app U c))
  have ev : (σ ≫ m).appLE U ⊤ landing c = 1 :=
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE σ m U ⊤ landing) c).trans e
  have atU : (σ ≫ m).appLE U ⊤ landing = (Scheme.ΓSpecIso Γ(G, U)).inv := by
    exact (app_congr (origin_translate g LG a) landing hu.fromSpec_preimage_self.ge).trans
      (fromSpec_appLE_top _ hu)
  rw [atU] at ev
  have c1 : c = 1 := by
    have v := congrArg (fun x => (Scheme.ΓSpecIso Γ(G, U)).hom x) ev
    rw [← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply, map_one] at v
    exact v
  rw [eq, c1, one_smul]

/-- Every point has a neighbourhood where the form is normalized at all test points. -/
def LocallyNormal (ω : Γ(g.topDifferentials d, ⊤)) :=
  ∀ x : G, ∃ U : G.Opens, x ∈ U ∧
    ∀ (C : Type u) [CommRing C] [Algebra K C] (a : SchemeHomOver (specMap K C) g),
      ⊤ ≤ a.val ⁻¹ᵁ U → NormalAt g LG d z a ω

theorem glue_normal (hz : IsFrameOn z E) (unit : ⊤ ≤ (LG.one (𝟙 _)).val ⁻¹ᵁ E)
    (free : Scheme.Modules.IsInvertible (g.topDifferentials d)) :
    ∃ ω : Γ(g.topDifferentials d, ⊤), IsFrameOn ω ⊤ ∧ LocallyNormal g LG d z ω := by
  let M := g.topDifferentials d
  have charts (x : G) : ∃ (U : G.Opens) (s : Γ(M, U)), x ∈ U ∧ IsFrameOn s U ∧
      ∀ (C : Type u) [CommRing C] [Algebra K C] (a : SchemeHomOver (specMap K C) g),
        ⊤ ≤ a.val ⁻¹ᵁ U → NormalAt g LG d z a s := by
    obtain ⟨A, s, mem, hs⟩ := free.exists_isFrameOn x
    obtain ⟨U, hu, hx, i⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ A from mem)
    obtain ⟨t, ht, hn⟩ := normal_chart g LG d z hz unit hu ((hs.map (homOfLE i)).mono i)
    refine ⟨U, t, hx, ht, ?_⟩
    intro C _ _ a h
    exact normal_at_point g LG d z hu hn a h
  choose U t mem frame normal using charts
  have cover : ⊤ ≤ ⨆ x, U x := fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩
  have compat (x y : G) : res M (inf_le_left : U x ⊓ U y ≤ U x) (t x) =
      res M (inf_le_right : U x ⊓ U y ≤ U y) (t y) := by
    refine Stacks.Modules.sections_eq_of_basis M (W := fun A : G.affineOpens => A.val)
      (T := U x ⊓ U y) (fun V _ => AffineGluing.AffineSections.refineAffine V) le_rfl _ _ ?_
    intro W h
    have j := h.trans inf_le_left
    have k := h.trans inf_le_right
    let _ := g.sectionsAlgebra W.val
    let a : SchemeHomOver (specMap K Γ(G, W.val)) g :=
      ⟨W.property.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g W.property).symm⟩
    have hit : ⊤ ≤ a.val ⁻¹ᵁ W.val := W.property.fromSpec_preimage_self.ge
    change res M h (res M _ _) = res M h (res M _ _)
    rw [res_res, res_res]
    exact unique_at_chart g LG d z hz W.property
      (((frame x).map (homOfLE j)).mono j) (((frame y).map (homOfLE k)).mono k)
      (normal_restrict g LG d z (normal x _ a (hit.trans (a.val.preimage_mono j))) j hit)
      (normal_restrict g LG d z (normal y _ a (hit.trans (a.val.preimage_mono k))) k hit)
  obtain ⟨ω, glue⟩ := (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible
    M U ⊤ (fun _ => le_top) cover).2 t compat
  refine ⟨ω, (IsFrameOn.of_iSup (s := ω) U ?_).mono cover, ?_⟩
  · intro x
    apply isFrameOn_of_res (le_top : U x ≤ ⊤)
    rw [show res M (le_top : U x ≤ ⊤) ω = t x from glue x]
    exact frame x
  · intro x
    refine ⟨U x, mem x, ?_⟩
    intro C _ _ a h
    apply normal_extend g LG d z (le_top : U x ≤ ⊤)
    rw [show res M (le_top : U x ≤ ⊤) ω = t x from glue x]
    exact normal x C a h

section Test

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of B)) (f m : X ⟶ G)
    (pf : IsPullback f p g (specMap K B)) (pm : IsPullback m p g (specMap K B))
    (a : SchemeHomOver (specMap K B) g)

/-- On test points, the map acts by left multiplication by the given section. -/
def Action :=
  ∀ {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K)) (j : Y ⟶ X)
    (x b : SchemeHomOver y g), j ≫ p ≫ a.val = x.val → j ≫ f = b.val →
      j ≫ m = (LG.mul y x b).val

omit [SmoothOfRelativeDimension d g] in
theorem compose_action (act : Action g LG p f m a)
    {C : Type u} [CommRing C] [Algebra B C] [Algebra K C]
    (over : specMap B C ≫ specMap K B = specMap K C)
    (b : SchemeHomOver (specMap K C) g)
    (h : Space g C ⟶ X) (hp : h ≫ p = proj g C ≫ specMap B C)
    (hs : h ≫ f = translate g LG b) :
    h ≫ m = translate g LG (LG.mul _ ⟨specMap B C ≫ a.val,
      by rw [Category.assoc, a.property, over]⟩ b) := by
  let y := proj g C ≫ specMap K C
  let c : SchemeHomOver (specMap K C) g :=
    ⟨specMap B C ≫ a.val, by rw [Category.assoc, a.property, over]⟩
  let P := GoodReductionJacobian.schemeHomOverComp (proj g C) (show proj g C ≫ specMap K C = y
    from rfl) (f := g)
  let v : SchemeHomOver y g := ⟨second g C, (cartesian g C).w⟩
  refine (act y h (P c) (LG.mul y (P b) v) ?_ hs).trans ?_
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a.val) hp).trans (Category.assoc _ _ _))
  · change (LG.mul y (P c) (LG.mul y (P b) v)).val =
      (LG.mul y (P (LG.mul _ c b)) v).val
    unfold P
    rw [LG.mul_natural, LG.mul_assoc]

include pf pm in
/-- A test point of the product gives two normalized values. Translate by
its second coordinate and compare at the identity to detect the ratio. -/
theorem coeff_at_point (act : Action g LG p f m a)
    (hz : IsFrameOn z E) (ω : Γ(g.topDifferentials d, ⊤))
    (ρ : Γ(X, ⊤))
    (eq : transport g p m pm.w d ω = (show Γ(X, f ⁻¹ᵁ ⊤) from ρ) • transport g p f pf.w d ω)
    {W : X.Opens} (hw : IsAffineOpen W)
    (left : ∀ [Algebra K Γ(X, W)] (b : SchemeHomOver (specMap K Γ(X, W)) g),
      b.val = hw.fromSpec ≫ m → NormalAt g LG d z b ω)
    (right : ∀ [Algebra K Γ(X, W)] (b : SchemeHomOver (specMap K Γ(X, W)) g),
      b.val = hw.fromSpec ≫ f → NormalAt g LG d z b ω) :
    X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ρ = 1 := by
  let C : CommRingCat.{u} := Γ(X, W)
  let _ := p.sectionsAlgebra W
  let _ := ((algebraMap B C).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq' rfl
  have overBase : specMap B C ≫ specMap K B = specMap K C := by
    unfold specMap
    rw [← Spec.map_comp]
    rfl
  have hp : hw.fromSpec ≫ p = specMap B C := (specMap_algebraMap_eq_fromSpec_comp p hw).symm
  let c : SchemeHomOver (specMap K C) g :=
    ⟨specMap B C ≫ a.val, by rw [Category.assoc, a.property, overBase]⟩
  let b : SchemeHomOver (specMap K C) g := ⟨hw.fromSpec ≫ f,
    by rw [Category.assoc, pf.w, ← Category.assoc, hp, overBase]⟩
  let u := LG.mul _ c b
  have nu := left u (act _ hw.fromSpec c b
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.val) hp)) rfl).symm
  have nb := right b rfl
  have sq : translate g LG b ≫ g = (proj g C ≫ specMap B C) ≫ specMap K B := by
    rw [Category.assoc, overBase, (translate_pb g LG b).w]
  let H := pf.lift _ _ sq
  have h₁ : H ≫ f = translate g LG b := pf.lift_fst _ _ _
  have h₂ : H ≫ p = proj g C ≫ specMap B C := pf.lift_snd _ _ _
  have h₃ : H ≫ m = translate g LG u := compose_action g LG p f m a act overBase b H h₂ h₁
  have sectionEq : origin g LG C ≫ H = hw.fromSpec := by
    apply pf.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (origin g LG C ≫ ·) h₁).trans (origin_translate g LG b))
    · rw [Category.assoc, h₂, hp, ← Category.assoc,
        show origin g LG C ≫ proj g C = 𝟙 _ from pullback.lift_fst _ _ _, Category.id_comp]
  have eq' : res _ (le_refl (⊤ : X.Opens)) (transport g p m pm.w d ω) =
      ρ • res _ (le_refl (⊤ : X.Opens)) (transport g p f pf.w d ω) := by
    exact (map_le_refl _ _).trans
      (eq.trans (congrArg (fun x : Γ(p.topDifferentials d, ⊤) => ρ • x) (map_le_refl _ _).symm))
  have ratioEq := change_ratio g p (proj g C) H h₂ m f pm.w pf.w _ _
    (translate_pb g LG u).w (translate_pb g LG b).w h₃ h₁ d ω ω le_top le_top ρ eq'
    le_top le_top
  have r := Matches.coeff nu nb (transport_frame g _ _ d (cartesian g C) hz)
    _ _ le_top _ ratioEq
  have ev : hw.fromSpec.appTop ρ = 1 := by
    rw [← sectionEq, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
    change (origin g LG C).appLE ⊤ ⊤ le_top (H.appTop ρ) = 1 at r
    erw [Scheme.Hom.appLE_eq_app] at r
    exact r
  have pull := eval_res hw.fromSpec (le_top : W ≤ ⊤) hw.fromSpec_preimage_self.ge le_top ρ
  erw [Scheme.Modules.fromSpec_appLE_top, Scheme.Hom.appLE_eq_app] at pull
  have e : (Scheme.ΓSpecIso Γ(X, W)).inv (rO le_top ρ) = 1 := pull.trans ev
  have k := congrArg (fun x => (Scheme.ΓSpecIso Γ(X, W)).hom x) e
  rw [← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply, map_one] at k
  exact k

include pf pm in
theorem invariant (act : Action g LG p f m a)
    (hz : IsFrameOn z E) {ω : Γ(g.topDifferentials d, ⊤)} (hw : IsFrameOn ω ⊤)
    (normal : LocallyNormal g LG d z ω) :
    transport g p m pm.w d ω = transport g p f pf.w d ω := by
  have frm : IsFrameOn (transport g p m pm.w d ω) ⊤ := transport_frame g p m d pm hw
  have frf : IsFrameOn (transport g p f pf.w d ω) ⊤ := transport_frame g p f d pf hw
  obtain ⟨ρ, _, eq⟩ := frf.exists_isUnit_smul_eq frm le_rfl le_rfl
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply] at eq
  have localEq (x : X) : ∃ W : X.Opens, x ∈ W ∧
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ρ = 1 := by
    obtain ⟨U, hu, nu⟩ := normal (m x)
    obtain ⟨V, hv, nv⟩ := normal (f x)
    let O := m ⁻¹ᵁ U ⊓ f ⁻¹ᵁ V
    obtain ⟨W, hW, hx, i⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ O from ⟨hu, hv⟩)
    refine ⟨W, hx, coeff_at_point g LG d z p f m pf pm a act hz ω ρ eq.symm hW ?_ ?_⟩
    · intro _ b e
      apply nu Γ(X, W) b
      rw [e]
      exact hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono (i.trans inf_le_left))
    · intro _ b e
      apply nv Γ(X, W) b
      rw [e]
      exact hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono (i.trans inf_le_right))
  choose W mem agree using localEq
  have one : ρ = 1 := X.sheaf.eq_of_locally_eq' W ⊤ (fun _ => homOfLE le_top)
    (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩) ρ 1
    (fun x => (agree x).trans (map_one _).symm)
  rw [one, one_smul] at eq
  exact eq.symm

end Test

section Coordinates

variable {X : Scheme.{u}} {W : X.Opens} (hw : IsAffineOpen W)

include hw in
omit [SmoothOfRelativeDimension d g] in
theorem coordinate (p : X ⟶ Spec (.of B)) (f : X ⟶ G)
    (hf : f ≫ g = p ≫ specMap K B) (hu : IsAffineOpen U) (i : W ≤ f ⁻¹ᵁ U)
    (ω : Γ(g.topDifferentials d, ⊤)) :
    let _ := g.sectionsAlgebra U
    let _ := p.sectionsAlgebra W
    let _ := (f.appLE U W i).hom.toAlgebra
    ∀ [Algebra K Γ(X, W)] [IsScalarTower K B Γ(X, W)]
      [IsScalarTower K Γ(G, U) Γ(X, W)]
      (η : ⋀[Γ(G, U)]^d (g.kaehlerPresheaf.obj (op U))),
      g.topToSections d U η = res _ le_top ω →
      p.topToSections d W (TopFormOrder.topFormMap K B Γ(G, U) Γ(X, W) d η) =
        res _ (le_top : W ≤ ⊤) (transport g p f hf d ω) := by
  intro _ _ _ _ _ _ η e
  have comp : res _ i (transport g p f hf d (g.topToSections d U η)) =
      p.topToSections d W (TopFormOrder.topFormMap K B Γ(G, U) Γ(X, W) d η) :=
    (exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
      g p f hf d).choose_spec U hu W hw i η
  rw [← comp, e, transport_res]
  exact res_res _ _ _ _

omit [SmoothOfRelativeDimension d g] in
theorem chart_ring {Y : Scheme.{u}} (O : X.Opens) (f : X ⟶ Y)
    (D : Y.Opens) (T : O.toScheme.Opens) (i : O.ι ''ᵁ T ≤ f ⁻¹ᵁ D)
    (j : T ≤ (O.ι ≫ f) ⁻¹ᵁ D) :
    f.appLE D (O.ι ''ᵁ T) i = (O.ι ≫ f).appLE D T j := by
  have e := Scheme.Hom.appLE_comp_appLE O.ι f D (O.ι ''ᵁ T) T i (O.ι.preimage_image_eq T).ge
  erw [Scheme.Opens.ι_appLE, Scheme.Hom.appLE_map] at e
  exact e

private theorem chart_sectionsRingMap {Y : Scheme.{u}} (f : X ⟶ Y)
    {D : Y.Opens} (hd : IsAffineOpen D) (T : (f ⁻¹ᵁ D).toScheme.Opens)
    (i : (f ⁻¹ᵁ D).ι ''ᵁ T ≤ f ⁻¹ᵁ D) :
    f.appLE D ((f ⁻¹ᵁ D).ι ''ᵁ T) i = ((f ∣_ D) ≫ hd.isoSpec.hom).sectionsRingMap T := by
  let O := f ⁻¹ᵁ D
  let p := (f ∣_ D) ≫ hd.isoSpec.hom
  have tri : p ≫ hd.fromSpec = O.ι ≫ f := by
    unfold p
    rw [← hd.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]
  have l : T ≤ (p ≫ hd.fromSpec) ⁻¹ᵁ D :=
    (le_top : T ≤ ⊤).trans (p.preimage_mono hd.fromSpec_preimage_self.ge)
  have l' : T ≤ (O.ι ≫ f) ⁻¹ᵁ D := fun x hx => i ⟨x, hx, rfl⟩
  have a := Scheme.Hom.appLE_comp_appLE p hd.fromSpec D ⊤ T hd.fromSpec_preimage_self.ge le_top
  rw [Scheme.Modules.fromSpec_appLE_top] at a
  rw [chart_ring O _ _ T i l']
  exact (app_congr tri.symm l' l).trans a.symm

include hw in
omit [SmoothOfRelativeDimension d g] in
private theorem coordinate_eq_of_transport_eq (p : X ⟶ Spec (.of B)) (f h : X ⟶ G)
    (hf : f ≫ g = p ≫ specMap K B) (hh : h ≫ g = p ≫ specMap K B)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (i : W ≤ f ⁻¹ᵁ U) (j : W ≤ h ⁻¹ᵁ V)
    (ω : Γ(g.topDifferentials d, ⊤))
    (he : transport g p f hf d ω = transport g p h hh d ω)
    (r : CommRingCat.of B ⟶ Γ(X, W)) (s : Γ(G, U) ⟶ Γ(X, W)) (t : Γ(G, V) ⟶ Γ(X, W))
    (hr : r = p.sectionsRingMap W) (hs : s = f.appLE U W i) (ht : t = h.appLE V W j) :
    let _ := g.sectionsAlgebra U
    let _ := g.sectionsAlgebra V
    let _ := r.hom.toAlgebra
    let _ := s.hom.toAlgebra
    let _ := t.hom.toAlgebra
    ∀ [Algebra K Γ(X, W)] [IsScalarTower K B Γ(X, W)]
      [IsScalarTower K Γ(G, U) Γ(X, W)] [IsScalarTower K Γ(G, V) Γ(X, W)]
      (ξ : ⋀[Γ(G, U)]^d (g.kaehlerPresheaf.obj (op U)))
      (η : ⋀[Γ(G, V)]^d (g.kaehlerPresheaf.obj (op V))),
      g.topToSections d U ξ = res _ le_top ω →
      g.topToSections d V η = res _ le_top ω →
      TopFormOrder.topFormMap K B Γ(G, U) Γ(X, W) d ξ =
        TopFormOrder.topFormMap K B Γ(G, V) Γ(X, W) d η := by
  subst r s t
  intro _ _ _ _ _ ax tb tu tv ξ η hξ hη
  apply (p.topToSections_bijective_of_isAffineOpen d hw).injective
  have lhs := @coordinate _ _ _ g _ _ _ d _ _ _ hw p f hf hu i ω ax tb tu
  have rhs := @coordinate _ _ _ g _ _ _ d _ _ _ hw p h hh hv j ω ax tb tv
  exact (lhs ξ hξ).trans
    ((congrArg ((p.topDifferentials d).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)
      he).trans (rhs η hη).symm)

omit [SmoothOfRelativeDimension d g] in
theorem restricted_pb (hv : IsAffineOpen V) (f : pullback g g ⟶ G)
    (pb : IsPullback f (pullback.fst g g) g g) :
    let _ := g.sectionsAlgebra V
    IsPullback ((pullback.fst g g ⁻¹ᵁ V).ι ≫ f) ((pullback.fst g g ∣_ V) ≫ hv.isoSpec.hom)
      g (specMap K Γ(G, V)) := by
  intro _
  have triangle : hv.isoSpec.hom ≫ specMap K Γ(G, V) = V.ι ≫ g := by
    have e : specMap K Γ(G, V) = hv.fromSpec ≫ g :=
      specMap_algebraMap_eq_fromSpec_comp g hv
    rw [e, ← hv.isoSpec_inv_ι, Category.assoc hv.isoSpec.inv, Iso.hom_inv_id_assoc]
  exact ((isPullback_morphismRestrict (pullback.fst g g) V).flip.paste_horiz pb).of_iso
    (.refl _) (.refl _) hv.isoSpec (.refl _) (by rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom,
      Category.id_comp]) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans triangle.symm)

theorem chart_invariant (hz : IsFrameOn z E) {ω : Γ(g.topDifferentials d, ⊤)}
    (frame : IsFrameOn ω ⊤) (normal : LocallyNormal g LG d z ω) (hv : IsAffineOpen V) :
    let _ := g.sectionsAlgebra V
    let p := (pullback.fst g g ∣_ V) ≫ hv.isoSpec.hom
    transport g p _ (restricted_pb g hv _ LG.isPullback_mul_fst).w d ω =
      transport g p _ (restricted_pb g hv _ (IsPullback.of_hasPullback g g).flip).w d ω := by
  intro _ p
  let j := (pullback.fst g g ⁻¹ᵁ V).ι
  let a : SchemeHomOver (specMap K Γ(G, V)) g :=
    ⟨hv.fromSpec, (specMap_algebraMap_eq_fromSpec_comp g hv).symm⟩
  have e : p ≫ a.val = j ≫ pullback.fst g g := by
    change ((pullback.fst g g ∣_ V) ≫ hv.isoSpec.hom) ≫ hv.fromSpec = _
    rw [← hv.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]
  refine invariant g LG d z p (j ≫ pullback.snd g g) (j ≫ mulMap g LG)
    (restricted_pb g hv _ (IsPullback.of_hasPullback g g).flip)
    (restricted_pb g hv _ LG.isPullback_mul_fst) a ?_ hz frame normal
  intro Y y l x b hx hb
  rw [e] at hx
  exact (Category.assoc _ _ _).symm.trans (comp_mulMap_eq g LG y (l ≫ j) x b
    ((Category.assoc _ _ _).trans hx) ((Category.assoc _ _ _).trans hb))

end Coordinates

end TranslationForms

end

end AbelianVarieties.NOSProofs.InvariantTopForms

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.InvariantTopForms
open TranslationForms
universe u

theorem exists_isFrameOn_topDifferentials_forall_topFormMap_appLE_mul_eq
    {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K))
    [Smooth g] (LG : RelativeGroupLaw K g) (d : ℕ) [SmoothOfRelativeDimension d g] :
    ∃ ω : Γ(g.topDifferentials d, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
      ∀ (V U' U'' : G.Opens) (_hV : IsAffineOpen V) (_hU' : IsAffineOpen U')
        (_hU'' : IsAffineOpen U'')
        (W : (pullback g g).Opens) (_hW : IsAffineOpen W)
        (hWV : W ≤ pullback.fst g g ⁻¹ᵁ V) (hWU' : W ≤ pullback.snd g g ⁻¹ᵁ U')
        (hWU'' : W ≤ (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).val ⁻¹ᵁ U''),
        let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        let _ : Algebra K Γ(pullback g g, W) := (pullback.fst g g ≫ g).sectionsAlgebra W
        let : Algebra Γ(G, V) Γ(pullback g g, W) := ((pullback.fst g g).appLE V W hWV).hom.toAlgebra
        let : Algebra Γ(G, U') Γ(pullback g g, W) := ((pullback.snd g g).appLE U' W
          hWU').hom.toAlgebra
        let : Algebra Γ(G, U'') Γ(pullback g g, W) :=
          ((LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).val.appLE U'' W hWU'').hom.toAlgebra
        ∀ [IsScalarTower K Γ(G, V) Γ(pullback g g, W)] [IsScalarTower K Γ(G, U') Γ(pullback g g, W)]
          [IsScalarTower K Γ(G, U'') Γ(pullback g g, W)],
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(pullback g g, W) d ω'' =
            TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(pullback g g, W) d ω' := by
  have free : Scheme.Modules.IsInvertible (g.topDifferentials d) :=
    (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp
      (g.isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension d).2
  let e := (LG.one (𝟙 _)).val
  let pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨E, z, mem, hz⟩ := free.exists_isFrameOn (e pt)
  have unit : ⊤ ≤ e ⁻¹ᵁ E := by
    intro x _
    rw [Subsingleton.elim x pt]
    exact mem
  obtain ⟨ω, frame, normal⟩ := glue_normal g LG d z hz unit free
  refine ⟨ω, frame, ?_⟩
  intro V U D hv hu hd W hw i j k
  let O := pullback.fst g g ⁻¹ᵁ V
  let p := (pullback.fst g g ∣_ V) ≫ hv.isoSpec.hom
  obtain ⟨T, rfl⟩ : ∃ T : O.toScheme.Opens, O.ι ''ᵁ T = W :=
    ⟨_, AlgebraicGeometry.image_preimage_ι (show W ≤ O from i)⟩
  have ht := (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion O.ι).mp hw
  have j' : T ≤ (O.ι ≫ pullback.snd g g) ⁻¹ᵁ U := fun x hx => j ⟨x, hx, rfl⟩
  have k' : T ≤ (O.ι ≫ mulMap g LG) ⁻¹ᵁ D := fun x hx => k ⟨x, hx, rfl⟩
  have base := chart_sectionsRingMap (pullback.fst g g) hv T i
  intro av au ad ax ab ac ae tb tc te η ξ hη hξ
  exact @coordinate_eq_of_transport_eq _ _ _ g _ _ _ d _ _ _ _ ht p _ _
    (restricted_pb g hv _ LG.isPullback_mul_fst).w
    (restricted_pb g hv _ (IsPullback.of_hasPullback g g).flip).w hd hu k' j' ω
    (chart_invariant g LG d z hz frame normal hv) _ _ _
    base (chart_ring O _ _ T k k') (chart_ring O _ _ T j j') ax tb te tc ξ η hξ hη

end GoodReductionJacobian.RelativeGroupLaw

end
