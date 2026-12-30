/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.NoetherianSpace
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.GluingDensity
public import Nyll.SchemeTheory.LocalGeometry.Normality
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

/-!
# Quasi-finite charts for glued partial group laws

Glue the translated multiplication charts and use normality to upgrade quasi-finite charts
with a dense inverse to open immersions. Reuse the existing translation and associativity frames.
-/

@[expose] public section

section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    TopologicalSpace Topology

universe u

open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (Ua Ub V2 Ya bY bY_ι bY_ι_assoc ch ch_fst ch_fst_y' ch_snd fst_y
    isOpenImmersion_Θ isPullback_jA isPullback_Θ jA jA_fst jA_snd kA kA_fst kA_snd
    la la_ι_assoc range_ch rho universallyOpen_m Θ Θ_fst Θ_fst_y Θ_snd Θ_snd_assoc θ θ_ι θ_ι_assoc)
open scoped AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure
  (dense_of_forall_dense_fibre)
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts (dense_of_forall_maximal_mem)

namespace AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing

namespace TranslationGluing

theorem exists_lift_of_isClosedImmersion {D G Z : Scheme.{u}} [IsReduced D] (f : D ⟶ Z) (γ : G ⟶ Z)
    [IsClosedImmersion γ] (h : Set.range f.base ⊆ Set.range γ.base) : ∃ g : D ⟶ G, g ≫ γ = f := by
  exact IsClosedImmersion.exists_lift_of_isReduced_of_range_subset γ f h

/-- Glue along actual open embeddings. In addition to the restriction equations,
record the test for local quasi-finiteness supplied by this very cover. -/
private theorem assemble {B S Z : Scheme.{u}} (p : B ⟶ S) (s : Z ⟶ S)
    {I : Type} (X : I → Scheme.{u}) (k : ∀ i, X i ⟶ B)
    (op : ∀ i, IsOpenImmersion (k i)) (cov : ∀ b : B, ∃ i, b ∈ Set.range (k i))
    (g : ∀ i, X i ⟶ Z) (base : ∀ i, g i ≫ s = k i ≫ p)
    (agree : ∀ i j {T : Scheme.{u}} (u : T ⟶ X i) (v : T ⟶ X j),
      IsOpenImmersion u → IsOpenImmersion v → u ≫ k i = v ≫ k j → u ≫ g i = v ≫ g j) :
    (∃ F : B ⟶ Z, F ≫ s = p ∧ ∀ i, k i ≫ F = g i) ∧
    (∀ {A : Scheme.{u}} (f : B ⟶ A), (∀ i, IsOpenImmersion (k i ≫ f)) → LocallyQuasiFinite f) := by
  let C : B.OpenCover :=
    { I₀ := I
      X := X
      f := k
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨cov, op⟩ }
  have compat (i j : I) : pullback.fst (k i) (k j) ≫ g i = pullback.snd (k i) (k j) ≫ g j := by
    have : IsOpenImmersion (k i) := op i
    have : IsOpenImmersion (k j) := op j
    exact agree i j _ _ inferInstance inferInstance pullback.condition
  constructor
  · refine ⟨C.glueMorphisms g compat, C.hom_ext _ _ ?_, C.ι_glueMorphisms g compat⟩
    intro i
    exact (C.ι_glueMorphisms_assoc g compat i s).trans (base i)
  · intro A f test
    have : IsZariskiLocalAtSource (@LocallyQuasiFinite.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.QuasiFinite)
    apply IsZariskiLocalAtSource.of_openCover (P := @LocallyQuasiFinite) C
    intro i
    have : IsOpenImmersion (k i ≫ f) := test i
    exact inferInstanceAs (LocallyQuasiFinite (k i ≫ f))

theorem exists_sup_extension {B Z S : Scheme.{u}} [IsReduced B] (p : B ⟶ S) (s : Z ⟶ S) [IsSeparated
    s]
    (D₁ D₂ : B.Opens) (M₁ : (D₁ : Scheme.{u}) ⟶ Z) (M₂ : (D₂ : Scheme.{u}) ⟶ Z)
    (hM₁ : M₁ ≫ s = D₁.ι ≫ p) (hM₂ : M₂ ≫ s = D₂.ι ≫ p)
    (W : B.Opens) (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) (hcl : ((D₁ ⊓ D₂ : B.Opens) : Set B) ⊆ closure (W :
      Set B))
    (hagree : B.homOfLE hW₁ ≫ M₁ = B.homOfLE hW₂ ≫ M₂) :
    ∃ M : ((D₁ ⊔ D₂ : B.Opens) : Scheme.{u}) ⟶ Z,
      B.homOfLE (le_sup_left : D₁ ≤ D₁ ⊔ D₂) ≫ M = M₁ ∧
      B.homOfLE (le_sup_right : D₂ ≤ D₁ ⊔ D₂) ≫ M = M₂ ∧ M ≫ s = (D₁ ⊔ D₂).ι ≫ p := by
  let E := D₁ ⊔ D₂
  let l := B.homOfLE (show D₁ ≤ E from le_sup_left)
  let r := B.homOfLE (show D₂ ≤ E from le_sup_right)
  have left : l ≫ E.ι = D₁.ι := Scheme.homOfLE_ι _ _
  have right : r ≫ E.ι = D₂.ι := Scheme.homOfLE_ι _ _
  have cross {T : Scheme.{u}} (u : T ⟶ D₁) (v : T ⟶ D₂) [IsOpenImmersion u]
      (eq : u ≫ l = v ≫ r) : u ≫ M₁ = v ≫ M₂ := by
    let f := u ≫ D₁.ι
    have fac : f = v ≫ D₂.ι := by
      unfold f
      rw [← left, ← right, ← Category.assoc, eq, Category.assoc]
    have : IsReduced T := isReduced_of_isOpenImmersion f
    let H := f ⁻¹ᵁ W
    have : IsDominant H.ι := by
      apply AlgebraicGeometry.Opens.isDominant_ι (U := H)
      change Dense (f ⁻¹' (W : Set B))
      intro x
      rw [← f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
      exact hcl (show f x ∈ D₁ ⊓ D₂ from ⟨(u x).property, by rw [fac]; exact (v x).property⟩)
    let w := f ∣_ W
    have ww : w ≫ W.ι = H.ι ≫ f := morphismRestrict_ι _ _
    have a : H.ι ≫ u = w ≫ B.homOfLE hW₁ := by
      apply (cancel_mono D₁.ι).mp
      rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, ww]
    have b : H.ι ≫ v = w ≫ B.homOfLE hW₂ := by
      apply (cancel_mono D₂.ι).mp
      rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, ww, fac]
    refine ext_of_isDominant_of_isSeparated s ?_ H.ι ?_
    · rw [Category.assoc, Category.assoc, hM₁, hM₂, ← Category.assoc, ← Category.assoc, ← fac]
    · rw [reassoc_of% a, reassoc_of% b, hagree]
  let X : Bool → Scheme.{u} := fun i => match i with | false => D₁ | true => D₂
  let k : ∀ i, X i ⟶ E := fun i => match i with | false => l | true => r
  let g : ∀ i, X i ⟶ Z := fun i => match i with | false => M₁ | true => M₂
  have op : ∀ i, IsOpenImmersion (k i) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsOpenImmersion l)
    · exact inferInstanceAs (IsOpenImmersion r)
  have cov (x : E) : ∃ i, x ∈ Set.range (k i) := by
    rcases x.property with h | h
    · exact ⟨false, ⟨x.val, h⟩, Subtype.ext (by change (l ≫ E.ι) _ = _; rw [left]; rfl)⟩
    · exact ⟨true, ⟨x.val, h⟩, Subtype.ext (by change (r ≫ E.ι) _ = _; rw [right]; rfl)⟩
  have base : ∀ i, g i ≫ s = k i ≫ E.ι ≫ p := by
    rintro (_ | _)
    · exact hM₁.trans (by rw [← Category.assoc, left])
    · exact hM₂.trans (by rw [← Category.assoc, right])
  refine (assemble (E.ι ≫ p) s X k op cov g base ?_).1.elim ?_
  · rintro (_ | _) (_ | _) T u v hu hv eq
    · exact congrArg (· ≫ M₁) ((cancel_mono l).mp eq)
    · exact cross u v eq
    · exact (cross v u eq.symm).symm
    · exact congrArg (· ≫ M₂) ((cancel_mono r).mp eq)
  · rintro F ⟨h, e⟩
    exact ⟨F, e false, e true, h⟩

section Translate

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

theorem dense_fibre_jA (S : Set ↑(pullback y y)) (s : Spec (CommRingCat.of R))
    (hS : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = a.base s} →
      ↑(pullback y y)) ⁻¹' S)) :
    Dense ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' ((jA y a ha).base ⁻¹' S)) := by
  apply AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity.dense_fibre_of_isPullback
    _ y _ a (isPullback_jA y a ha) s
  exact hS

theorem dense_Ub
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y)))) :
    Dense ((Ub y U a ha : Y.Opens) : Set Y) := by
  apply dense_of_forall_dense_fibre y
  intro b
  exact dense_fibre_jA y a ha _ b (hU₁ (a b))

variable {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y)

/-- Insert the section into the first coordinate of the multiplication graph. -/
abbrev sA : pullback y y ⟶ pullback (pullback.fst y y ≫ y) y :=
  let t := pullback.fst y y ≫ y
  let c : SchemeHomOver t y := ⟨pullback.fst y y ≫ y ≫ a, by rw [Category.assoc,
    Category.assoc, ha, Category.comp_id]⟩
  pairOverBase (t := t) (f := pullback.fst y y ≫ y)
    ⟨pairOverBase c (show SchemeHomOver t y from ⟨pullback.fst y y, rfl⟩),
      by rw [pullback.lift_fst_assoc]; exact c.property⟩
    (show SchemeHomOver t y from ⟨pullback.snd y y, pullback.condition.symm⟩)

variable (g₀ : (U : Scheme.{u}) ⟶ G) (hg₀ : g₀ ≫ γ = NeronModelInfra.multiplicationGraph y U m)
include hg₀ in
theorem translate {Y' : Scheme.{u}} {y' : Y' ⟶ Spec (CommRingCat.of R)} (ι τ : SchemeHomOver y y')
    (hΓa : pullback.snd γ (sA y a ha) ≫ pullback.fst y y ≫ τ.val = pullback.snd γ (sA y a ha) ≫
      pullback.snd y y ≫ ι.val)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : T ⟶ Y) (hx : x ≫ y = t) (w : T ⟶ (U :
      Scheme.{u}))
    (hw₁ : w ≫ U.ι ≫ pullback.fst y y = t ≫ a) (hw₂ : w ≫ U.ι ≫ pullback.snd y y = x) :
    x ≫ τ.val = w ≫ m.val ≫ ι.val := by
  let pair := pullback.lift (f := y) (g := y) x (w ≫ m.val)
    (by rw [hx, Category.assoc, m.property, reassoc_of% hw₁, ha, Category.comp_id])
  have e : w ≫ U.ι = pair ≫ sA y a ha ≫ firstSecondProjection y := by
    apply pullback.hom_ext
    · simp only [pair, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, hw₁,
        reassoc_of% hx]
    · simp only [pair, Category.assoc, pullback.lift_snd, hw₂, pullback.lift_fst]
  have h : (w ≫ g₀) ≫ γ = pair ≫ sA y a ha := by
    rw [Category.assoc, hg₀]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      exact e
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  let r := pullback.lift (f := γ) (g := sA y a ha) (w ≫ g₀) pair h
  have eq := congrArg (fun z => r ≫ z) hΓa
  simpa only [r, pullback.lift_snd_assoc, pair, pullback.lift_fst_assoc, Category.assoc] using eq

end Translate

section

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
variable (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → p.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ U.ι ≫
        pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
        q.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)

include hassoc in
theorem onChart {Z : Scheme.{u}} (i : Y ⟶ Z) [Mono i]
    {T : Scheme.{u}} (u v p q : T ⟶ U)
    (a : u ≫ U.ι ≫ pullback.snd y y ≫ i = v ≫ U.ι ≫ pullback.fst y y ≫ i)
    (b : p ≫ U.ι ≫ pullback.fst y y ≫ i = u ≫ m.val ≫ i)
    (c : p ≫ U.ι ≫ pullback.snd y y ≫ i = v ≫ U.ι ≫ pullback.snd y y ≫ i)
    (d : q ≫ U.ι ≫ pullback.fst y y ≫ i = u ≫ U.ι ≫ pullback.fst y y ≫ i)
    (e : q ≫ U.ι ≫ pullback.snd y y ≫ i = v ≫ m.val ≫ i) :
    p ≫ m.val ≫ i = q ≫ m.val ≫ i := by
  simp only [← Category.assoc, cancel_mono] at a b c d e ⊢
  simp only [Category.assoc] at a b c d e
  let t := u ≫ U.ι ≫ pullback.fst y y ≫ y
  have hv : v ≫ U.ι ≫ pullback.fst y y ≫ y = t := by
    rw [← reassoc_of% a, ← fst_y]
  exact hassoc t ⟨u, rfl⟩ ⟨v, hv⟩ ⟨p, by rw [reassoc_of% b, m.property]⟩
    ⟨q, by rw [reassoc_of% d]⟩ a b c d e

variable {Z : Scheme.{u}} (z : Z ⟶ Spec (.of R))

theorem dense_image_ch [Smooth z] [LocallyOfFiniteType z] [QuasiCompact z] [IsNoetherianRing R]
    (i : SchemeHomOver y z) [IsOpenImmersion i.val]
    (h : ∀ p : Z, (∀ q : Z, q ⤳ p → z q = z p → q = p) → p ∈ Set.range i.val)
    {S : Set ↑(pullback y y)} (hs : Dense S) : Dense (ch y z i i '' S) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := {}
  have d : Dense (Set.range i.val) :=
    dense_of_forall_maximal_mem fun x hx => h x fun t e _ => hx t e
  refine DenseRange.dense_image ?_ (ch y z i i).continuous hs
  rw [DenseRange, range_ch]
  exact (d.preimage (pullback.fst z z).isOpenMap).inter_of_isOpen_right
    (d.preimage (pullback.snd z z).isOpenMap)
    ((pullback.snd z z).continuous.isOpen_preimage _ i.val.isOpenEmbedding.isOpen_range)

/-- An input chart together with its two graph projections. -/
private structure Piece where
  X : Scheme.{u}
  j : X ⟶ pullback z z
  g : X ⟶ Z
  op : IsOpenImmersion j
  base : g ≫ z = j ≫ pullback.fst z z ≫ z
  one : X ⟶ pullback z z
  two : X ⟶ pullback z z
  op₁ : IsOpenImmersion one
  op₂ : IsOpenImmersion two
  a : one ≫ pullback.fst z z = j ≫ pullback.fst z z
  b : one ≫ pullback.snd z z = g
  c : two ≫ pullback.fst z z = g
  d : two ≫ pullback.snd z z = j ≫ pullback.snd z z

private theorem gluePieces [IsSeparated z] [IsReduced (pullback z z)] {I : Type}
    (P : I → Piece z) (o : I) (dense : DenseRange (P o).j.base)
    (compat : ∀ i {T : Scheme.{u}} (u : T ⟶ (P o).X) (v : T ⟶ (P i).X),
      IsOpenImmersion v → u ≫ (P o).j = v ≫ (P i).j → u ≫ (P o).g = v ≫ (P i).g) :
    ∃ (D : (pullback z z).Opens) (F : SchemeHomOver (D.ι ≫ pullback.fst z z ≫ z) z),
      LocallyQuasiFinite (firstMultiplicationChart z D F) ∧
      LocallyQuasiFinite (secondMultiplicationChart z D F) ∧
      ∀ i, ∃ k : (P i).X ⟶ D, k ≫ D.ι = (P i).j ∧ k ≫ F.val = (P i).g := by
  have op (i : I) : IsOpenImmersion (P i).j := (P i).op
  let D := ⨆ i, (P i).j.opensRange
  have sub (i : I) : Set.range (P i).j.base ⊆ Set.range D.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun a => (P a).j.opensRange) i
  let k (i : I) := IsOpenImmersion.lift D.ι _ (sub i)
  have e (i : I) : k i ≫ D.ι = (P i).j := IsOpenImmersion.lift_fac _ _ _
  have ok (i : I) : IsOpenImmersion (k i) := by
    have : IsOpenImmersion (k i ≫ D.ι) := by rw [e]; exact op i
    exact IsOpenImmersion.of_comp _ D.ι
  have cover (x : D) : ∃ i, x ∈ Set.range (k i) := by
    obtain ⟨i, t, ht⟩ := Opens.mem_iSup.mp x.property
    refine ⟨i, t, D.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, e]
    exact ht
  have base (i : I) : (P i).g ≫ z = k i ≫ D.ι ≫ pullback.fst z z ≫ z := by
    rw [(P i).base, ← Category.assoc (k i) D.ι, e]
  have agree (i j : I) {T : Scheme.{u}} (u : T ⟶ (P i).X) (v : T ⟶ (P j).X)
      (hu : IsOpenImmersion u) (hv : IsOpenImmersion v) (h : u ≫ k i = v ≫ k j) :
      u ≫ (P i).g = v ≫ (P j).g := by
    have : IsOpenImmersion (P i).j := op i
    have : IsOpenImmersion (P o).j := op o
    let f := u ≫ (P i).j
    have eq : f = v ≫ (P j).j := by
      unfold f
      rw [← e i, ← e j, ← Category.assoc, h, Category.assoc]
    have : IsReduced T := isReduced_of_isOpenImmersion f
    let l := pullback.fst f (P o).j
    let r := pullback.snd f (P o).j
    have : IsDominant l := by
      refine ⟨?_⟩
      unfold l
      rw [DenseRange, Scheme.Pullback.range_fst]
      exact (show Dense (Set.range (P o).j.base) from dense).preimage f.isOpenMap
    have a : r ≫ (P o).j =
      (l ≫ u) ≫ (P i).j := by rw [Category.assoc]; exact pullback.condition.symm
    have b : r ≫ (P o).j = (l ≫ v) ≫ (P j).j := by
      rw [Category.assoc, ← eq]
      exact pullback.condition.symm
    refine ext_of_isDominant_of_isSeparated z ?_ l ?_
    · rw [Category.assoc, base, Category.assoc v, base, reassoc_of% h]
    · rw [← Category.assoc, ← Category.assoc l v, ← compat i r _ inferInstance a,
        compat j r _ inferInstance b]
  obtain ⟨⟨F, hF, res⟩, test⟩ := assemble (D.ι ≫ pullback.fst z z ≫ z) z
    (fun i => (P i).X) k ok cover (fun i => (P i).g) base agree
  let M : SchemeHomOver (D.ι ≫ pullback.fst z z ≫ z) z := ⟨F, hF⟩
  refine ⟨D, M, test _ ?_, test _ ?_, fun i => ⟨k i, e i, res i⟩⟩
  · intro i
    have eq : k i ≫ firstMultiplicationChart z D M = (P i).one := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, e, (P i).a]
      · rw [Category.assoc, pullback.lift_snd, (P i).b]
        exact res i
    rw [eq]
    exact (P i).op₁
  · intro i
    have eq : k i ≫ secondMultiplicationChart z D M = (P i).two := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, (P i).c]
        exact res i
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, e, (P i).d]
    rw [eq]
    exact (P i).op₂

private theorem basic_chart_lift
    (i j : SchemeHomOver y z) (D : (pullback z z).Opens)
    (M : SchemeHomOver (D.ι ≫ pullback.fst z z ≫ z) z)
    (k : (U : Scheme.{u}) ⟶ D) (hk : k ≫ D.ι = U.ι ≫ ch y z i j)
    (ek : k ≫ M.val = m.val ≫ i.val)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)) :
    ∃ w' : SchemeHomOver t (D.ι ≫ pullback.fst z z ≫ z),
      w'.val ≫ D.ι ≫ pullback.fst z z = w.val ≫ U.ι ≫ pullback.fst y y ≫ i.val ∧
      w'.val ≫ D.ι ≫ pullback.snd z z = w.val ≫ U.ι ≫ pullback.snd y y ≫ j.val ∧
      w'.val ≫ M.val = w.val ≫ m.val ≫ i.val := by
  refine ⟨⟨w.val ≫ k, by
    rw [Category.assoc, reassoc_of% hk, ch_fst_y', w.property]⟩, ?_, ?_, ?_⟩
  · change (w.val ≫ k) ≫ D.ι ≫ pullback.fst z z = _
    rw [Category.assoc, reassoc_of% hk, ch_fst]
  · change (w.val ≫ k) ≫ D.ι ≫ pullback.snd z z = _
    rw [Category.assoc, reassoc_of% hk, ch_snd]
  · change (w.val ≫ k) ≫ M.val = _
    rw [Category.assoc, ek]

variable (i j : SchemeHomOver y z) [IsOpenImmersion i.val] [IsOpenImmersion j.val]
  [IsOpenImmersion (firstMultiplicationChart y U m)]
  [IsOpenImmersion (secondMultiplicationChart y U m)]

private def basicPiece : Piece z where
  X := U
  j := U.ι ≫ ch y z i j
  g := m.val ≫ i.val
  op := inferInstance
  base := by rw [Category.assoc, i.property, m.property, Category.assoc, ch_fst_y']
  one := firstMultiplicationChart y U m ≫ ch y z i i
  two := secondMultiplicationChart y U m ≫ ch y z i j
  op₁ := inferInstance
  op₂ := inferInstance
  a := by rw [Category.assoc, ch_fst, pullback.lift_fst_assoc, Category.assoc, Category.assoc,
    ch_fst]
  b := by rw [Category.assoc, ch_snd, pullback.lift_snd_assoc]
  c := by rw [Category.assoc, ch_fst, pullback.lift_fst_assoc]
  d := by rw [Category.assoc, ch_snd, pullback.lift_snd_assoc, Category.assoc, Category.assoc,
    ch_snd]

variable (a : Spec (.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

/-- For the input (x,d), the operation is evaluated at (xa,d). Pull the first shear
back along translation to get the chart (x,(xa)d). -/
private def lastPiece : Piece z := by
  let e := (V2 y U m a ha).ι
  let v := θ y U m a ha
  let b := bY y U a ha
  let t := Θ y U m a ha
  let h := (Ya y U a ha).ι
  have : IsOpenImmersion t := isOpenImmersion_Θ y U m a ha
  have vt : v ≫ U.ι = e ≫ t := θ_ι y U m a ha
  have : IsOpenImmersion v := by
    have : IsOpenImmersion (v ≫ U.ι) := by rw [vt]; infer_instance
    exact IsOpenImmersion.of_comp _ U.ι
  let f := v ≫ firstMultiplicationChart y U m
  have cond : f ≫ pullback.fst y y = (e ≫ b) ≫ rho y U m a ha := by
    unfold f
    rw [Category.assoc, pullback.lift_fst, reassoc_of% vt, Θ_fst, Category.assoc]
  let sq := isPullback_Θ y U m a ha
  let w := sq.lift f (e ≫ b) cond
  have wt : w ≫ t = f := sq.lift_fst _ _ _
  have wb : w ≫ b = e ≫ b := sq.lift_snd _ _ _
  have : IsOpenImmersion w := by
    have : IsOpenImmersion (w ≫ t) := by rw [wt]; infer_instance
    exact IsOpenImmersion.of_comp _ t
  refine ⟨_, e ≫ h ≫ ch y z i j, v ≫ m.val ≫ i.val, inferInstance, ?_,
    w ≫ h ≫ ch y z i i, v ≫ secondMultiplicationChart y U m ≫ ch y z i j,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, i.property, m.property, reassoc_of% vt, Θ_fst_y,
      Category.assoc, Category.assoc, ch_fst_y']
  · have k : h ≫ pullback.fst y y = b ≫ (Ua y U a ha).ι := (bY_ι y U a ha).symm
    simp only [Category.assoc, ch_fst, reassoc_of% k, reassoc_of% wb]
  · have k : h ≫ pullback.snd y y = t ≫ pullback.snd y y := (Θ_snd y U m a ha).symm
    simp only [Category.assoc, ch_snd, reassoc_of% k, reassoc_of% wt]
    unfold f
    rw [Category.assoc, pullback.lift_snd_assoc]
  · simp only [Category.assoc, ch_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, ch_snd, pullback.lift_snd_assoc, reassoc_of% vt]
    exact congrArg (e ≫ ·) (Θ_snd_assoc y U m a ha j.val)

omit [IsOpenImmersion (firstMultiplicationChart y U m)]
  [IsOpenImmersion (secondMultiplicationChart y U m)] in
/-- Use the two restriction squares to enter the translated chart. -/
private theorem enter {T : Scheme.{u}} (u v : T ⟶ U)
    (s : u ≫ U.ι ≫ pullback.snd y y = u ≫ U.ι ≫ pullback.fst y y ≫ y ≫ a)
    (h : v ≫ U.ι ≫ pullback.fst y y = u ≫ m.val) :
    ∃ w : T ⟶ V2 y U m a ha,
      w ≫ (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.fst y y =
        u ≫ U.ι ≫ pullback.fst y y ∧ w ≫ θ y U m a ha = v := by
  let x := u ≫ U.ι ≫ pullback.fst y y
  have eq : x ≫ kA y a ha = u ≫ U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, kA_fst, Category.comp_id, Category.assoc]
    · simp only [x, Category.assoc, kA_snd, s]
  let A := (isPullback_morphismRestrict (kA y a ha) U).flip
  let b := A.lift x u eq
  have bx : b ≫ (Ua y U a ha).ι = x := A.lift_fst _ _ _
  have bu : b ≫ la y U a ha = u := A.lift_snd _ _ _
  let B := isPullback_Θ y U m a ha
  have eq' : (v ≫ U.ι) ≫ pullback.fst y y = b ≫ rho y U m a ha := by
    rw [Category.assoc, h, rho]
    exact (congrArg (· ≫ m.val) bu).symm.trans (Category.assoc _ _ _)
  let q := B.lift _ _ eq'
  have qb : q ≫ bY y U a ha = b := B.lift_snd _ _ _
  have qv : q ≫ Θ y U m a ha = v ≫ U.ι := B.lift_fst _ _ _
  let C := (isPullback_morphismRestrict (Θ y U m a ha) U).flip
  let w := C.lift _ _ qv
  have wq : w ≫ (V2 y U m a ha).ι = q := C.lift_fst _ _ _
  refine ⟨w, ?_, C.lift_snd _ _ _⟩
  erw [← Category.assoc w, wq, ← bY_ι, ← Category.assoc q, qb, bx]

end

private theorem translated_chart_lift
    {R : Type u} [CommRing R] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (z : Z ⟶ Spec (.of R)) (ι τ : SchemeHomOver y z)
    (a : Spec (.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (D : (pullback z z).Opens) (M : SchemeHomOver (D.ι ≫ pullback.fst z z ≫ z) z)
    (k : (V2 y U m a ha : Scheme.{u}) ⟶ D)
    (hk : k ≫ D.ι = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ ch y z ι τ)
    (ek : k ≫ M.val = θ y U m a ha ≫ m.val ≫ ι.val)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (d : SchemeHomOver t y)
    (u v : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y))
    (s : u.val ≫ U.ι ≫ pullback.snd y y = t ≫ a)
    (l : v.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val)
    (r : v.val ≫ U.ι ≫ pullback.snd y y = d.val) :
    ∃ w' : SchemeHomOver t (D.ι ≫ pullback.fst z z ≫ z),
      w'.val ≫ D.ι ≫ pullback.fst z z = u.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
      w'.val ≫ D.ι ≫ pullback.snd z z = d.val ≫ τ.val ∧
      w'.val ≫ M.val = v.val ≫ m.val ≫ ι.val := by
  obtain ⟨w, left, right⟩ := enter y U m a ha u.val v.val (by rw [reassoc_of% u.property, s]) l
  have snd : w ≫ (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.snd y y = d.val := by
    rw [← Θ_snd y U m a ha, ← θ_ι_assoc, reassoc_of% right, r]
  refine ⟨⟨w ≫ k, by
    rw [Category.assoc, reassoc_of% hk, ch_fst_y', reassoc_of% left, u.property]⟩, ?_, ?_, ?_⟩
  · change (w ≫ k) ≫ D.ι ≫ pullback.fst z z = _
    rw [Category.assoc, reassoc_of% hk, ch_fst, reassoc_of% left]
  · change (w ≫ k) ≫ D.ι ≫ pullback.snd z z = _
    rw [Category.assoc, reassoc_of% hk, ch_snd, reassoc_of% snd]
  · change (w ≫ k) ≫ M.val = _
    rw [Category.assoc, ek, reassoc_of% right]

end TranslationGluing
end AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing

open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing

namespace NeronModelInfra

theorem exists_opens_locallyQuasiFinite_forall_exists_comp_eq_of_glue_translate_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → p.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ U.ι ≫
        pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
        q.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)
    {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y) [IsClosedImmersion γ]
    (hΓ : Set.range γ.base =
      closure (Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.val
        m.property.symm).base))
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι τ : SchemeHomOver y y') [IsOpenImmersion ι.val] [IsOpenImmersion τ.val]
    (hιd : ∀ p : Y', (∀ p' : Y',
      p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.val.base)
    (hΓa : pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.fst y y ≫ τ.val =
          pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.snd y y ≫ ι.val) :
    ∃ (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'),
      LocallyQuasiFinite
          (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)) ∧
      LocallyQuasiFinite
          (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫ pullback.fst
        y y ≫ y)),
        ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.val ≫ U'.ι ≫ pullback.fst y' y' = w.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
          w'.val ≫ U'.ι ≫ pullback.snd y' y' = w.val ≫ U.ι ≫ pullback.snd y y ≫ ι.val ∧
          w'.val ≫ m'.val = w.val ≫ m.val ≫ ι.val) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫ pullback.fst
        y y ≫ y)),
        ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.val ≫ U'.ι ≫ pullback.fst y' y' = w.val ≫ U.ι ≫ pullback.fst y y ≫ τ.val ∧
          w'.val ≫ U'.ι ≫ pullback.snd y' y' = w.val ≫ U.ι ≫ pullback.snd y y ≫ ι.val ∧
          w'.val ≫ m'.val = w.val ≫ m.val ≫ τ.val) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (d : SchemeHomOver t y)
          (u v : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
        u.val ≫ U.ι ≫ pullback.snd y y = t ≫ a →
        v.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → v.val ≫ U.ι ≫ pullback.snd y y = d.val →
        ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
          w'.val ≫ U'.ι ≫ pullback.snd y' y' = d.val ≫ τ.val ∧
          w'.val ≫ m'.val = v.val ≫ m.val ≫ ι.val) := by
  have : IsOpenImmersion (firstMultiplicationChart y U m) := hΦ
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  have : IsReduced (pullback y' y') :=
    AlgebraicGeometry.isReduced_of_smooth_of_isReduced (pullback.fst y' y' ≫ y')
  have : IsReduced (U : Scheme.{u}) :=
    AlgebraicGeometry.isReduced_of_smooth_of_isReduced
      (U.ι ≫ pullback.fst y y ≫ y)
  have : UniversallyOpen m.val := universallyOpen_m y U m
  have sub : Set.range (multiplicationGraph y U m).base ⊆ Set.range γ.base := by
    rw [hΓ]
    exact subset_closure
  obtain ⟨g, hg⟩ := exists_lift_of_isClosedImmersion _ _ sub
  let B := Ub y U a ha
  have large : Dense (B : Set Y) := dense_Ub y U a ha hU₁
  have move {T : Scheme.{u}} (x : T ⟶ Y) (H : T.Opens) (hx : H ≤ x ⁻¹ᵁ B) :
      ∃ w : (H : Scheme.{u}) ⟶ U,
        w ≫ U.ι ≫ pullback.fst y y = H.ι ≫ x ≫ y ≫ a ∧
        w ≫ U.ι ≫ pullback.snd y y = H.ι ≫ x ∧ H.ι ≫ x ≫ τ.val = w ≫ m.val ≫ ι.val := by
    let w := (x ≫ jA y a ha).resLE U H hx
    have e : w ≫ U.ι = H.ι ≫ x ≫ jA y a ha := Scheme.Hom.resLE_comp_ι _ _
    have l : w ≫ U.ι ≫ pullback.fst y y = H.ι ≫ x ≫ y ≫ a := by rw [reassoc_of% e, jA_fst]
    have r : w ≫ U.ι ≫ pullback.snd y y = H.ι ≫ x := by rw [reassoc_of% e, jA_snd, Category.comp_id]
    refine ⟨w, l, r, ?_⟩
    rw [← Category.assoc]
    exact translate y U m a ha γ g hg ι τ hΓa _ _ rfl w
      (by rw [l]; simp only [Category.assoc]) r
  let P : Option Bool → Piece y'
    | none => basicPiece y U m y' ι ι
    | some false => basicPiece y U m y' τ ι
    | some true => lastPiece y U m y' ι τ a ha
  have dense : DenseRange (P none).j.base := by
    change Dense (Set.range ((ch y y' ι ι).base ∘ U.ι.base))
    rw [Set.range_comp, Scheme.Opens.range_ι]
    exact dense_image_ch y y' ι hιd (dense_of_forall_dense_fibre (pullback.fst y y) _ hU₁)
  have compat (i : Option Bool) {T : Scheme.{u}} (u : T ⟶ (P none).X) (v : T ⟶ (P i).X)
      (hv : IsOpenImmersion v) (eq : u ≫ (P none).j = v ≫ (P i).j) :
      u ≫ (P none).g = v ≫ (P i).g := by
    have : IsOpenImmersion (P i).j := (P i).op
    have : IsReduced T := isReduced_of_isOpenImmersion (v ≫ (P i).j)
    have overBase : (u ≫ (P none).g) ≫ y' = (v ≫ (P i).g) ≫ y' := by
      rw [Category.assoc, (P none).base, Category.assoc v, (P i).base, reassoc_of% eq]
    have l := congrArg (· ≫ pullback.fst y' y') eq
    have r := congrArg (· ≫ pullback.snd y' y') eq
    cases i with
    | none =>
      have : Mono (P none).j := inferInstance
      rw [(cancel_mono (P none).j).mp eq]
    | some b =>
      cases b
      · change T ⟶ U at v
        have : IsOpenImmersion v := hv
        let x := v ≫ U.ι ≫ pullback.fst y y
        let z := v ≫ m.val
        let H := x ⁻¹ᵁ B ⊓ z ⁻¹ᵁ B
        have : IsDominant H.ι := AlgebraicGeometry.Opens.isDominant_ι (U := H)
          ((large.preimage x.isOpenMap).inter_of_isOpen_left (large.preimage z.isOpenMap)
            (x ⁻¹ᵁ B).isOpen)
        refine ext_of_isDominant_of_isSeparated y' overBase H.ι ?_
        obtain ⟨p, pl, pr, pm⟩ := move x H inf_le_left
        obtain ⟨q, ql, qr, qm⟩ := move z H inf_le_right
        simp only [P, basicPiece, Category.assoc, ch_fst, ch_snd] at l r ⊢
        erw [Category.assoc] at l r
        simp only [Category.assoc, ch_fst, ch_snd] at l r
        have test := onChart y U m hassoc ι.val p (H.ι ≫ v) (H.ι ≫ u) q
          (by simp only [Category.assoc, reassoc_of% pr]; rfl)
          (by erw [Category.assoc]; simpa only [Category.assoc, l, x] using pm)
          (by erw [Category.assoc, r, Category.assoc])
          (by rw [reassoc_of% ql, reassoc_of% pl]
              simp only [x, z, Category.assoc, reassoc_of% m.property])
          (by simp only [Category.assoc, reassoc_of% qr]; rfl)
        erw [← Category.assoc H.ι u]; simpa only [Category.assoc, z] using! test.trans qm.symm
      · change T ⟶ V2 y U m a ha at v
        let e := (V2 y U m a ha).ι
        have : IsOpenImmersion v := hv
        let h := (Ya y U a ha).ι
        let d := v ≫ e ≫ h ≫ pullback.snd y y
        let H := d ⁻¹ᵁ B
        have : IsDominant H.ι :=
          AlgebraicGeometry.Opens.isDominant_ι (U := H) (large.preimage d.isOpenMap)
        refine ext_of_isDominant_of_isSeparated y' overBase H.ι ?_
        obtain ⟨q, ql, qr, qm⟩ := move d H le_rfl
        let b := v ≫ e ≫ bY y U a ha ≫ la y U a ha
        let c := v ≫ θ y U m a ha
        have bl : b ≫ U.ι ≫ pullback.fst y y = v ≫ e ≫ h ≫ pullback.fst y y := by
          simp only [b, h, Category.assoc, la_ι_assoc, kA_fst, Category.comp_id, bY_ι]
        have br : b ≫ U.ι ≫ pullback.snd y y = d ≫ y ≫ a := by
          unfold b d h
          simp only [Category.assoc, la_ι_assoc, kA_snd, bY_ι_assoc]
          rw [reassoc_of% fst_y y]
        have cl : c ≫ U.ι ≫ pullback.fst y y = b ≫ m.val := by
          simp only [c, b, e, Category.assoc, θ_ι_assoc, Θ_fst, rho]
        have cr : c ≫ U.ι ≫ pullback.snd y y = d := by
          simp only [c, d, h, e, Category.assoc, θ_ι_assoc, Θ_snd]
        simp only [P, basicPiece, lastPiece, Category.assoc, ch_fst, ch_snd] at l r ⊢
        erw [Category.assoc] at l r
        simp only [Category.assoc, ch_fst, ch_snd] at l r
        have t := onChart y U m hassoc ι.val (H.ι ≫ b) q (H.ι ≫ c) (H.ι ≫ u)
          (by simp only [Category.assoc, reassoc_of% br, reassoc_of% ql])
          (by rw [Category.assoc, reassoc_of% cl]; simp only [b, Category.assoc])
          (by rw [Category.assoc, reassoc_of% cr, reassoc_of% qr, Category.assoc])
          (by erw [Category.assoc]; simp only [Category.assoc, l, reassoc_of% bl, e, h])
          (by erw [Category.assoc]; simpa only [Category.assoc, r, d, e, h] using qm)
        erw [← Category.assoc H.ι u]; simpa only [Category.assoc, c] using! t.symm
  obtain ⟨D, M, L, R', res⟩ := gluePieces y' P none dense compat
  refine ⟨D, M, L, R', ?_, ?_, ?_⟩
  · intro T t w
    obtain ⟨k, hk, ek⟩ := res none
    exact basic_chart_lift y U m y' ι ι D M k hk ek t w
  · intro T t w
    obtain ⟨k, hk, ek⟩ := res (some false)
    exact basic_chart_lift y U m y' τ ι D M k hk ek t w
  · intro T t d u v s l r
    obtain ⟨k, hk, ek⟩ := res (some true)
    exact translated_chart_lift y U m y' ι τ a ha D M k hk ek t d u v s l r

end NeronModelInfra

end
end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    TopologicalSpace Topology

universe u

open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (ch ch_fst ch_snd ch_fst_assoc ch_snd_assoc range_ch)
open scoped AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (dense_image_ch onChart)
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure (dense_of_forall_dense_fibre)

namespace AbelianVarieties.NOSProofs.QuasiFiniteLawExtension.LawExtension

/-- Replace one coordinate by a universally open operation. The construction works
in either orientation of the product square. -/
private theorem replaceCoordinate {S Y P W T : Scheme.{u}} {y : Y ⟶ S}
    {l r : P ⟶ Y} (sq : IsPullback l r y y) (e : W ⟶ P) [IsOpenImmersion e]
    (m : W ⟶ Y) [UniversallyOpen m] (base : m ≫ y = (e ≫ r) ≫ y)
    {L R : T ⟶ W} (pair : IsPullback L R (e ≫ r) (e ≫ l))
    (u : T ⟶ P) (left : u ≫ l = L ≫ m) (right : u ≫ r = R ≫ e ≫ r) :
    UniversallyOpen u := by
  let a := pullback.fst (e ≫ r) l
  let b := pullback.snd (e ≫ r) l
  have eq : a ≫ (e ≫ r) = b ≫ l := pullback.condition
  have overBase : (a ≫ m) ≫ y = (b ≫ r) ≫ y := by
    rw [Category.assoc, base, ← Category.assoc, eq, Category.assoc, sq.w, Category.assoc]
  let v := sq.lift (a ≫ m) (b ≫ r) overBase
  have vl : v ≫ l = a ≫ m := sq.lift_fst _ _ _
  have vr : v ≫ r = b ≫ r := sq.lift_snd _ _ _
  have cart : IsPullback v a l m := by
    refine IsPullback.of_right ?_ vl sq.flip
    rw [vr, base]
    exact (IsPullback.of_hasPullback (e ≫ r) l).flip.paste_horiz sq.flip
  have : UniversallyOpen v :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) cart.flip inferInstance
  let i := pair.isoPullback.hom ≫ pullback.map (e ≫ r) (e ≫ l) (e ≫ r) l
    (𝟙 _) e (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _)
  have ia : i ≫ a = L := by
    simp only [i, a, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id,
      pair.isoPullback_hom_fst]
  have ib : i ≫ b = R ≫ e := by
    unfold i b
    rw [Category.assoc, pullback.map, pullback.lift_snd, ← Category.assoc,
      pair.isoPullback_hom_snd]
  have factor : u = i ≫ v := sq.hom_ext
    (by rw [left, Category.assoc, vl, ← Category.assoc, ia])
    (by rw [right, Category.assoc, vr, ← Category.assoc i, ib, Category.assoc])
  rw [factor]
  infer_instance

section

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
  (D : (pullback y y).Opens) (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)

/-- Equality of iterated products can be checked on a single dense family of pairs.
Take the inverse image of this family under all four evaluations of a triple. -/
private theorem checkOnPairs [IsDomain R] [IsDiscreteValuationRing R] [Smooth y]
    [IsSeparated y] [UniversallyOpen M.val] {W : Scheme.{u}} (j : W ⟶ D)
    [IsOpenImmersion (j ≫ D.ι)] (large : DenseRange (j ≫ D.ι).base)
    (check : ∀ {T : Scheme.{u}} (u v p q : T ⟶ W),
      u ≫ j ≫ D.ι ≫ pullback.snd y y = v ≫ j ≫ D.ι ≫ pullback.fst y y →
      p ≫ j ≫ D.ι ≫ pullback.fst y y = u ≫ j ≫ M.val →
      p ≫ j ≫ D.ι ≫ pullback.snd y y = v ≫ j ≫ D.ι ≫ pullback.snd y y →
      q ≫ j ≫ D.ι ≫ pullback.fst y y = u ≫ j ≫ D.ι ≫ pullback.fst y y →
      q ≫ j ≫ D.ι ≫ pullback.snd y y = v ≫ j ≫ M.val →
      p ≫ j ≫ M.val = q ≫ j ≫ M.val) : FF y D M = GG y D M := by
  have : UniversallyOpen (mulFst y D M) :=
    replaceCoordinate (IsPullback.of_hasPullback y y) D.ι M.val
      (by rw [M.property, Category.assoc, pullback.condition])
      (IsPullback.of_hasPullback _ _) _ (mulFst_fst y D M) (mulFst_snd y D M)
  have : UniversallyOpen (mulSnd y D M) :=
    replaceCoordinate (IsPullback.of_hasPullback y y).flip D.ι M.val
      (by rw [M.property, Category.assoc]) (IsPullback.of_hasPullback _ _).flip _
      (mulSnd_snd y D M) (mulSnd_fst y D M)
  let a := (A y D M).ι ≫ Q12 y D
  let b := (A y D M).ι ≫ Q23 y D
  let c := dF y D M
  let d := dG y D M
  have : UniversallyOpen (c ≫ D.ι) := by rw [show c ≫ D.ι = _ from dF_ι y D M]; infer_instance
  have : UniversallyOpen (d ≫ D.ι) := by rw [show d ≫ D.ι = _ from dG_ι y D M]; infer_instance
  let V (x : (A y D M : Scheme.{u}) ⟶ D) := (x ≫ D.ι) ⁻¹ᵁ (j ≫ D.ι).opensRange
  let H := (V a ⊓ V b) ⊓ (V c ⊓ V d)
  have dense (x : (A y D M : Scheme.{u}) ⟶ D) [UniversallyOpen (x ≫ D.ι)] :
      Dense (V x : Set ↑(A y D M)) :=
    (show Dense (Set.range (j ≫ D.ι).base) from large).preimage (x ≫ D.ι).isOpenMap
  have : IsDominant H.ι := AlgebraicGeometry.Opens.isDominant_ι (U := H)
    (((dense a).inter_of_isOpen_left (dense b) (V a).isOpen).inter_of_isOpen_left
      ((dense c).inter_of_isOpen_left (dense d) (V c).isOpen) (V a ⊓ V b).isOpen)
  have : IsReduced (A y D M : Scheme.{u}) :=
    AlgebraicGeometry.isReduced_of_smooth_of_isReduced
      ((A y D M).ι ≫ Q12 y D ≫ D.ι ≫ pullback.fst y y ≫ y)
  refine ext_of_isDominant_of_isSeparated y
    ((FF_y y D M).trans (GG_y y D M).symm) H.ι ?_
  have lifts (x : (A y D M : Scheme.{u}) ⟶ D) (hx : H ≤ V x) :
      ∃ w : (H : Scheme.{u}) ⟶ W, w ≫ j = H.ι ≫ x := by
    have sub : Set.range (H.ι ≫ x ≫ D.ι).base ⊆ Set.range (j ≫ D.ι).base := by
      rintro _ ⟨z, rfl⟩
      exact hx z.property
    refine ⟨IsOpenImmersion.lift (j ≫ D.ι) _ sub, (cancel_mono D.ι).mp ?_⟩
    rw [Category.assoc, IsOpenImmersion.lift_fac, Category.assoc]
  obtain ⟨u, hu⟩ := lifts a (le_trans inf_le_left inf_le_left)
  obtain ⟨v, hv⟩ := lifts b (le_trans inf_le_left inf_le_right)
  obtain ⟨p, hp⟩ := lifts c (le_trans inf_le_right inf_le_left)
  obtain ⟨q, hq⟩ := lifts d (le_trans inf_le_right inf_le_right)
  have test := check u v p q
  simp only [reassoc_of% hu, reassoc_of% hv, reassoc_of% hp, reassoc_of% hq,
    c, d, dF_ι_assoc, dG_ι_assoc, mulFst_fst, mulFst_snd,
    mulSnd_fst, mulSnd_snd] at test
  apply test <;> simp only [a, b, Category.assoc, Q12_snd]

variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
variable (hUD : U ≤ D) (hM : (pullback y y).homOfLE hUD ≫ M.val = m.val)
variable (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → p.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ U.ι ≫
        pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
        q.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)


include hM hassoc in
theorem assoc_ext [IsDomain R] [IsDiscreteValuationRing R] [Smooth y] [IsSeparated y]
    [UniversallyOpen M.val]
    (hU : Dense (U : Set ↑(pullback y y)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (u v p q : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y))
    (h₁ : u.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ D.ι ≫ pullback.fst y y)
    (h₂ : p.val ≫ D.ι ≫ pullback.fst y y = u.val ≫ M.val)
    (h₃ : p.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ D.ι ≫ pullback.snd y y)
    (h₄ : q.val ≫ D.ι ≫ pullback.fst y y = u.val ≫ D.ι ≫ pullback.fst y y)
    (h₅ : q.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ M.val) :
    p.val ≫ M.val = q.val ≫ M.val := by
  let j := (pullback y y).homOfLE hUD
  have eq : j ≫ D.ι = U.ι := Scheme.homOfLE_ι _ _
  have : IsOpenImmersion (j ≫ D.ι) := by rw [eq]; infer_instance
  have dense : DenseRange (j ≫ D.ι).base := by
    rw [eq, DenseRange, Scheme.Opens.range_ι]
    exact hU
  refine assoc_of_FF_eq_GG y D M (checkOnPairs y D M j dense ?_) t u v p q h₁ h₂ h₃ h₄ h₅
  intro B a b c d
  simpa only [j, Scheme.homOfLE_ι_assoc, hM, Category.comp_id] using
    onChart y U m hassoc (𝟙 Y) a b c d

end

/-- Apply the normal-target criterion using the inverse on the image of an
arbitrary dense test scheme. Both shears use the same test scheme. -/
private theorem upgrade {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) {T : Scheme.{u}} (w : T ⟶ U) (hw : DenseRange w.base)
    (f : (U : Scheme.{u}) ⟶ pullback y y) [LocallyQuasiFinite f]
    (overBase : f ≫ pullback.fst y y ≫ y = U.ι ≫ pullback.fst y y ≫ y)
    (g : T ⟶ pullback y y) [IsOpenImmersion g] (agree : w ≫ f = g)
    (large : DenseRange g.base) : IsOpenImmersion f := by
  let b := pullback.fst y y ≫ y
  have : IsLocallyNoetherian (pullback y y) := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace ↑(pullback y y) := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian (pullback y y) := {}
  have : NoetherianSpace ↑(U : Scheme.{u}) := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsReduced (U : Scheme.{u}) :=
    AlgebraicGeometry.isReduced_of_smooth_of_isReduced (U.ι ≫ b)
  have : IsSeparated (f ≫ b) := by unfold b; rw [overBase]; infer_instance
  have : IsSeparated f := IsSeparated.of_comp f b
  have : LocallyOfFiniteType (f ≫ b) := by unfold b; rw [overBase]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f b
  refine isOpenImmersion_of_locallyQuasiFinite_of_isIntegrallyClosed_stalk_of_denseRange f
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R b)
    g.opensRange large (g.isoOpensRange.inv ≫ w) ?_ ?_
  · rw [Category.assoc, agree, Scheme.Hom.isoOpensRange_inv_comp]
  · apply (show Dense (Set.range w.base) from hw).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨g.isoOpensRange.hom x, by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]⟩

end AbelianVarieties.NOSProofs.QuasiFiniteLawExtension.LawExtension

open AbelianVarieties.NOSProofs.QuasiFiniteLawExtension.LawExtension

namespace NeronModelInfra

theorem isOpenImmersion_lift_and_forall_comp_eq_of_locallyQuasiFinite_of_forall_exists_comp_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → p.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ U.ι ≫
        pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
        q.val ≫ U.ι ≫ pullback.snd y y =
        v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι : SchemeHomOver y y') [IsOpenImmersion ι.val]
    (hιd : ∀ p : Y', (∀ p' : Y',
      p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.val.base)
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hext : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫
      pullback.fst y y ≫ y)),
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.val ≫ U'.ι ≫ pullback.fst y' y' = w.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
        w'.val ≫ U'.ι ≫ pullback.snd y' y' = w.val ≫ U.ι ≫ pullback.snd y y ≫ ι.val ∧
        w'.val ≫ m'.val = w.val ≫ m.val ≫ ι.val)
    [LocallyQuasiFinite
      (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
        ((Category.assoc _ _ _).trans m'.property.symm))]
    [LocallyQuasiFinite
      (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
        (m'.property.trans (by rw [Category.assoc, pullback.condition])))] :
    IsOpenImmersion
        (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
          ((Category.assoc _ _ _).trans m'.property.symm)) ∧
    IsOpenImmersion
        (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
          (m'.property.trans (by rw [Category.assoc, pullback.condition]))) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
      u.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ U'.ι ≫ pullback.fst y' y' →
      p.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ m'.val →
      p.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ U'.ι ≫ pullback.snd y' y' →
      q.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ U'.ι ≫ pullback.fst y' y' →
      q.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ m'.val →
      p.val ≫ m'.val = q.val ≫ m'.val) := by
  have : IsOpenImmersion (firstMultiplicationChart y U m) := hΦ
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  obtain ⟨w, left, right, value⟩ :=
    hext (U.ι ≫ pullback.fst y y ≫ y) ⟨𝟙 _, Category.id_comp _⟩
  simp only [Category.id_comp] at left right value
  let i := ch y y' ι ι
  have large (f : (U : Scheme.{u}) ⟶ pullback y y)
      (h : ∀ x : Y, Dense ((Subtype.val : {q : ↥(pullback y y) // pullback.fst y y q = x} → _)
        ⁻¹' Set.range f.base)) : DenseRange (f ≫ i).base := by
    change Dense (Set.range (i.base ∘ f.base))
    rw [Set.range_comp]
    exact dense_image_ch y y' ι hιd (dense_of_forall_dense_fibre (pullback.fst y y) _ h)
  have emb : w.val ≫ U'.ι = U.ι ≫ i := by
    apply pullback.hom_ext
    · rw [Category.assoc, left, Category.assoc, ch_fst]
    · rw [Category.assoc, right, Category.assoc, ch_snd]
  have : IsOpenImmersion (w.val ≫ U'.ι) := by rw [emb]; infer_instance
  have full : DenseRange (w.val ≫ U'.ι).base := by
    rw [emb]
    apply large
    rw [Scheme.Opens.range_ι]
    exact hU₁
  have dw : DenseRange w.val.base := by
    have d := (show Dense (Set.range (w.val ≫ U'.ι).base) from full).preimage
      U'.ι.isOpenEmbedding.isOpenMap
    apply d.mono
    rintro z ⟨a, ha⟩
    exact ⟨a, U'.ι.isOpenEmbedding.injective ha⟩
  have op : IsOpenImmersion (firstMultiplicationChart y' U' m') := by
    refine upgrade y' U' w.val dw _ ?_ (firstMultiplicationChart y U m ≫ i) ?_
      (large _ hΦ₁)
    · rw [pullback.lift_fst_assoc, Category.assoc]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, left, Category.assoc, ch_fst,
          pullback.lift_fst_assoc, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, value, Category.assoc, ch_snd,
          pullback.lift_snd_assoc]
  have op' : IsOpenImmersion (secondMultiplicationChart y' U' m') := by
    refine upgrade y' U' w.val dw _ ?_ (secondMultiplicationChart y U m ≫ i) ?_
      (large _ hΨ₁)
    · rw [pullback.lift_fst_assoc, m'.property]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, value, Category.assoc, ch_fst,
          pullback.lift_fst_assoc]
      · rw [Category.assoc, pullback.lift_snd, right, Category.assoc, ch_snd,
          pullback.lift_snd_assoc, Category.assoc]
  have : UniversallyOpen m'.val :=
    AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts.universallyOpen_m y' U' m'
  refine ⟨op, op', ?_⟩
  intro T t
  refine assoc_of_FF_eq_GG y' U' m' (checkOnPairs y' U' m' w.val full ?_) t
  intro B a b c d
  simpa only [left, right, value] using onChart y U m hassoc ι.val a b c d

end NeronModelInfra

end
end
