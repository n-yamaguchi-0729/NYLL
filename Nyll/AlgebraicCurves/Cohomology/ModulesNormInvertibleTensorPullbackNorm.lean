/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleGlueOfCocycle
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.GlueOfCocycleTwistIso
public import Nyll.SchemeTheory.Modules.Descent.UnitCocycleTrivializations
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.PullbackGlueOfCocycleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.NormSectionsMulMapEqNorm
public import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackPreimageIsoUnit
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.RefinementIsFrameOnNormMapEqNormFunSmul

/-!
# Norm symbols on a finite morphism

Use every frame over the inverse image of an open, with the frame itself
as part of the index. A change of frame acts on the corresponding symbol
by the norm of its coefficient. This makes a tensor of frames and a
pulled-back frame available as indices without any choices of refinements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace NormSymbols

noncomputable section

variable {X Y : Scheme.{u}} {π : X ⟶ Y} {L P : X.Modules} {M : Y.Modules}

private abbrev normalBase (Y : Scheme.{u}) :=
  ∀ W : Y.Opens, IsAffineOpen W → IsIntegrallyClosed Γ(Y, W)

private abbrev transfer (π : X ⟶ Y) (W : Y.Opens) : Γ(X, π ⁻¹ᵁ W) → Γ(Y, W) :=
  Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed.choose π W

private structure Chart (π : X ⟶ Y) (L : X.Modules) where
  domain : Y.Opens
  generator : Γ(L, π ⁻¹ᵁ domain)
  basis : IsFrameOn generator (π ⁻¹ᵁ domain)

private theorem around (π : X ⟶ Y) [IsFinite π] (line : IsInvertible L) (y : Y) :
    ∃ a : Chart π L, y ∈ a.domain := by
  obtain ⟨V, hy, ⟨e⟩⟩ :=
    IsInvertible.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite π line y
  obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit (M := L) (π ⁻¹ᵁ V) e
  exact ⟨⟨V, s, hs⟩, hy⟩

private theorem covers (π : X ⟶ Y) [IsFinite π] (line : IsInvertible L) :
    ⨆ a : Chart π L, a.domain = ⊤ :=
  top_le_iff.mp fun y _ => Opens.mem_iSup.mpr (around π line y)

private abbrev Change {Z : Scheme.{u}} {F : Z.Modules} {A B : Z.Opens}
    (s : Γ(F, A)) (t : Γ(F, B)) (g : Γ(Z, A ⊓ B)) : Prop :=
  F.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op t =
    g • F.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op s

private theorem coefficient (a b : Chart π L) :
    ∃ g : Γ(X, π ⁻¹ᵁ (a.domain ⊓ b.domain)), Change a.generator b.generator g := by
  obtain ⟨g, hg⟩ := (a.basis.bijective
    (W := π ⁻¹ᵁ (a.domain ⊓ b.domain)) (π.preimage_mono inf_le_left)
    (π.preimage_mono inf_le_left)).surjective
      (L.presheaf.map (homOfLE (π.preimage_mono inf_le_right)).op b.generator)
  exact ⟨g, hg.symm⟩

private structure Symbols (π : X ⟶ Y) (L : X.Modules) (M : Y.Modules) where
  value : ∀ a : Chart π L, Γ(M, a.domain)
  frame : ∀ a, IsFrameOn (value a) a.domain
  change : ∀ (a b : Chart π L) (g : Γ(X, π ⁻¹ᵁ (a.domain ⊓ b.domain))),
    Change a.generator b.generator g →
    Change (value a) (value b) (transfer π (a.domain ⊓ b.domain) g)

private theorem build (π : X ⟶ Y) (L : X.Modules) [IsFinite π] [Surjective π]
    [IsIntegral X] [IsIntegral Y] (normal : normalBase Y) :
    ∃ M, Nonempty (Symbols π L M) := by
  obtain ⟨mul, restrict, -, -⟩ :=
    Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed.choose_spec π
      normal
  obtain ⟨c, hc⟩ := exists_unitCocycle_map_eq_smul_of_isFrameOn
    (U := fun a : Chart π L => π ⁻¹ᵁ a.domain) Chart.generator Chart.basis
  let t (a b : Chart π L) := transfer π (a.domain ⊓ b.domain) (c.u a b)
  have localize (a b : Chart π L) {W : Y.Opens} (h : W ≤ a.domain ⊓ b.domain) :
      GlueOfCocycle.rO h (t a b) =
        transfer π W (GlueOfCocycle.rO (π.preimage_mono h) (c.u a b)) :=
    (restrict _ _ h _).symm
  let d : UnitCocycle (fun a : Chart π L => a.domain) :=
    { u := t
      refl := fun a => (congrArg (transfer π _) (c.refl a)).trans (mul _).1
      cocycle := by
        intro a b e
        rw [localize, localize, localize]
        exact ((mul _).2 _ _).symm.trans (congrArg (transfer π _) (c.cocycle a b e)) }
  refine ⟨glueOfCocycle d, ⟨⟨glueFrame d, isFrameOn_glueFrame d, ?_⟩⟩⟩
  intro a b g hg
  have eq : g = c.u a b :=
    (a.basis.bijective (W := π ⁻¹ᵁ (a.domain ⊓ b.domain))
      (π.preimage_mono inf_le_left) (π.preimage_mono inf_le_left)).injective
        (hg.symm.trans (hc a b))
  subst g
  exact map_glueFrame_eq_smul d a b

private theorem chooseModule (π : X ⟶ Y) (L : X.Modules) :
    ∃ M, ∀ [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y],
      normalBase Y → Nonempty (Symbols π L M) := by
  by_cases h : ∃ M, Nonempty (Symbols π L M)
  · obtain ⟨M, hM⟩ := h
    exact ⟨M, fun _ => hM⟩
  · exact ⟨𝟙_ Y.Modules, fun normal => (h (build π L normal)).elim⟩

private def lineNorm (π : X ⟶ Y) (L : X.Modules) : Y.Modules := (chooseModule π L).choose

private def symbols (π : X ⟶ Y) [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
    (normal : normalBase Y) (L : X.Modules) : Symbols π L (lineNorm π L) :=
  Classical.choice ((chooseModule π L).choose_spec normal)

private theorem compare {ι : Type u} (D : Symbols π L M) {Q : Y.Modules}
    (a : ι → Chart π L) (cover : ⨆ i, (a i).domain = ⊤)
    (v : ∀ i, Γ(Q, (a i).domain)) (basis : ∀ i, IsFrameOn (v i) (a i).domain)
    (matchCoeff : ∀ i j, ∃ g : Γ(X, π ⁻¹ᵁ ((a i).domain ⊓ (a j).domain)),
      Change (a i).generator (a j).generator g ∧
      Change (v i) (v j) (transfer π ((a i).domain ⊓ (a j).domain) g)) :
    Nonempty (M ≅ Q) := by
  refine ⟨(exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    _ cover (fun i => D.value (a i)) v (fun i => D.frame (a i)) basis ?_).choose⟩
  intro i j _
  obtain ⟨g, hg, hv⟩ := matchCoeff i j
  exact ⟨_, (D.change (a i) (a j) g hg).symm, hv.symm⟩

private theorem transport {A B : X.Opens} {s : Γ(L, A)} {t : Γ(L, B)} {g : Γ(X, A ⊓ B)}
    (h : Change s t g) (φ : L ≅ P) :
    Change (φ.hom.app A s) (φ.hom.app B t) g := by
  have natural {U V : X.Opens} (i : V ≤ U) (x : Γ(L, U)) :
      P.presheaf.map (homOfLE i).op (φ.hom.app U x) =
        φ.hom.app V (L.presheaf.map (homOfLE i).op x) :=
    (PresheafOfModules.naturality_apply φ.hom.val (homOfLE i).op x).symm
  unfold Change at h ⊢
  rw [natural, natural, h, φ.hom.app_smul]

private theorem iso [IsFinite π] (line : IsInvertible L) (φ : L ≅ P)
    (D : Symbols π L M) {Q : Y.Modules} (E : Symbols π P Q) : Nonempty (M ≅ Q) := by
  let b (a : Chart π L) : Chart π P :=
    ⟨a.domain, φ.hom.app _ a.generator, a.basis.map_iso φ⟩
  apply compare D id (covers π line) (fun a => E.value (b a)) (fun a => E.frame (b a))
  intro i j
  obtain ⟨g, hg⟩ := coefficient i j
  exact ⟨g, hg, E.change (b i) (b j) g (transport hg φ)⟩

private theorem multiply {A B : X.Opens} {s : Γ(L, A)} {t : Γ(L, B)}
    {p : Γ(P, A)} {q : Γ(P, B)} {g h : Γ(X, A ⊓ B)} (left : Change s t g)
    (right : Change p q h) : Change (tensorSections s p) (tensorSections t q) (g * h) := by
  unfold Change at *
  rw [map_homOfLE_tensorSections, map_homOfLE_tensorSections, left, right, tensorSections_smul_pair]

private structure Pair (π : X ⟶ Y) (L P : X.Modules) where
  fst : Chart π L
  snd : Γ(P, π ⁻¹ᵁ fst.domain)
  frame : IsFrameOn snd (π ⁻¹ᵁ fst.domain)

private theorem tensor [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
    (normal : normalBase Y) (line : IsInvertible L) (line' : IsInvertible P)
    (D : Symbols π L M) {Q R : Y.Modules} (E : Symbols π P Q) (F : Symbols π (L ⊗ P) R) :
    Nonempty (R ≅ M ⊗ Q) := by
  let b (i : Pair π L P) : Chart π P := ⟨i.fst.domain, i.snd, i.frame⟩
  let c (i : Pair π L P) : Chart π (L ⊗ P) :=
    ⟨i.fst.domain, tensorSections i.fst.generator i.snd, i.fst.basis.tensorSections i.frame⟩
  have cover : ⨆ i, (c i).domain = ⊤ := by
    refine top_le_iff.mp fun y _ => Opens.mem_iSup.mpr ?_
    obtain ⟨a, ha⟩ := around π line y
    obtain ⟨d, hd⟩ := around π line' y
    let W := a.domain ⊓ d.domain
    have l : π ⁻¹ᵁ W ≤ π ⁻¹ᵁ a.domain := π.preimage_mono inf_le_left
    have r : π ⁻¹ᵁ W ≤ π ⁻¹ᵁ d.domain := π.preimage_mono inf_le_right
    exact ⟨⟨⟨W, _, (a.basis.map (homOfLE l)).mono l⟩, _, (d.basis.map (homOfLE r)).mono r⟩,
      ha, hd⟩
  apply compare F c cover (fun i => tensorSections (D.value i.fst) (E.value (b i)))
    (fun i => (D.frame i.fst).tensorSections (E.frame (b i)))
  intro i j
  obtain ⟨g, hg⟩ := coefficient i.fst j.fst
  obtain ⟨h, hh⟩ := coefficient (b i) (b j)
  refine ⟨g * h, multiply hg hh, ?_⟩
  have mul :=
      (Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed.choose_spec
    π normal).1
  unfold transfer
  rw [(mul _).2]
  exact multiply (D.change i.fst j.fst g hg) (E.change (b i) (b j) h hh)

private theorem unit [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
    (normal : normalBase Y) (D : Symbols π (𝟙_ X.Modules) M) :
    Nonempty (M ≅ 𝟙_ Y.Modules) := by
  let a : Chart π (𝟙_ X.Modules) :=
    ⟨⊤, unitSection _, isFrameOn_unitSection _⟩
  have cover : ⨆ _ : ULift.{u} Unit, a.domain = ⊤ :=
    top_le_iff.mp fun _ _ => Opens.mem_iSup.mpr ⟨⟨()⟩, trivial⟩
  apply compare D (fun _ : ULift.{u} Unit => a) cover (fun _ => unitSection _)
    (fun _ => isFrameOn_unitSection _)
  intro i j
  refine ⟨1, ?_, ?_⟩
  · change Change (unitSection (X := X) (π ⁻¹ᵁ ⊤)) (unitSection (X := X) (π ⁻¹ᵁ ⊤)) 1
    unfold Change
    erw [map_unitSection, one_smul]
  · have mul :=
      (Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed.choose_spec
      π normal).1
    unfold Change transfer
    erw [(mul _).1, one_smul, map_unitSection]

private theorem pull {Z : Scheme.{u}} (f : Z ⟶ X) {A B : X.Opens}
    {s : Γ(L, A)} {t : Γ(L, B)} {g : Γ(X, A ⊓ B)} (h : Change s t g) :
    Change (pullbackLocalSection f s) (pullbackLocalSection f t) (f.app _ g) := by
  unfold Change at h
  have eq := congrArg (pullbackLocalSection f) h
  rw [pullbackLocalSection_smul, ← map_homOfLE_pullbackLocalSection,
    ← map_homOfLE_pullbackLocalSection] at eq
  exact eq

private theorem restrictChange {A B U V : X.Opens}
    {s : Γ(L, A)} {t : Γ(L, B)} {g : Γ(X, A ⊓ B)} (h : Change s t g)
    (l : U ≤ A) (r : V ≤ B) :
    Change (L.presheaf.map (homOfLE l).op s) (L.presheaf.map (homOfLE r).op t)
      (X.presheaf.map (homOfLE (inf_le_inf l r)).op g) := by
  unfold Change at h
  have eq := congrArg (L.presheaf.map (homOfLE (inf_le_inf l r)).op) h
  rw [L.map_smul] at eq
  unfold Change
  simp only [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp] at eq ⊢
  exact eq

private theorem baseChange [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
    (normal : normalBase Y) (line : IsInvertible L) (D : Symbols π L M)
    {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (p : X' ⟶ Y') (f : X' ⟶ X)
    (sq : IsPullback f p π g) [Flat g] [IsIntegral X'] [IsIntegral Y']
    (normal' : normalBase Y') {Q : Y'.Modules}
    (E : Symbols p ((Modules.pullback f).obj L) Q) :
    Nonempty ((Modules.pullback g).obj M ≅ Q) := by
  let F := (Modules.pullback f).obj L
  have eq (U : Y.Opens) : p ⁻¹ᵁ (g ⁻¹ᵁ U) = f ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]
  let a (i : Chart π L) : Chart p F :=
    ⟨g ⁻¹ᵁ i.domain, F.presheaf.map (homOfLE (eq i.domain).le).op
      (pullbackLocalSection f i.generator),
      ((i.basis.pullbackLocalSection f).map (homOfLE (eq i.domain).le)).mono (eq i.domain).le⟩
  have top : ⨆ i, (a i).domain = ⊤ := by
    refine top_le_iff.mp fun y _ => Opens.mem_iSup.mpr ?_
    obtain ⟨i, hi⟩ := around π line (g y)
    exact ⟨i, hi⟩
  suffices Nonempty (Q ≅ (Modules.pullback g).obj M) from this.map Iso.symm
  apply compare E a top (fun i => pullbackLocalSection g (D.value i))
    (fun i => (D.frame i).pullbackLocalSection g)
  intro i j
  obtain ⟨u, hu⟩ := coefficient i j
  have pulled := restrictChange (pull f hu) (eq i.domain).le (eq j.domain).le
  let v := X'.presheaf.map (eqToHom (eq (i.domain ⊓ j.domain))).op
    ((f.app (π ⁻¹ᵁ (i.domain ⊓ j.domain))).hom u)
  refine ⟨v, pulled, ?_⟩
  have hv : transfer p (g ⁻¹ᵁ (i.domain ⊓ j.domain)) v =
      (g.app _).hom (transfer π (i.domain ⊓ j.domain) u) :=
    (Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed.choose_spec
      π normal).2.2.2 g p f sq normal' _ u
  erw [hv]
  exact pull g (D.change i j u hu)

private theorem determinant [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
    [Flat π] [LocallyOfFinitePresentation π] (normal : normalBase Y)
    (d : ℕ) (rank : ∀ y : Y, π.finrank y = d)
    (line : IsInvertible L) (D : Symbols π L M) :
    Nonempty (M ≅ normModule π d L) := by
  choose u hu using fun i j : Chart π L => coefficient i j
  obtain ⟨-, restrict, affine, -⟩ :=
    Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed.choose_spec π
      normal
  obtain ⟨κ, W, r, cover, le, t, basis, transition⟩ :=
    exists_refinement_isFrameOn_normModule_map_eq_normFun_smul π d rank (transfer π)
      restrict affine (fun i : Chart π L => i.domain) L Chart.generator Chart.basis u hu
  let s (i : κ) := M.presheaf.map (homOfLE (le i)).op (D.value (r i))
  have hs (i : κ) : IsFrameOn (s i) (W i) :=
    ((D.frame _).map (homOfLE (le i))).mono (le i)
  refine ⟨(exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    W (cover.trans (covers π line)) s t hs basis ?_).choose⟩
  intro i j _
  have rel := D.change (r i) (r j) _ (hu _ _)
  exact ⟨_, (restrictChange rel (le i) (le j)).symm,
    (transition i j (inf_le_inf (le i) (le j))).symm⟩

private theorem emptyIso {Z : Scheme.{u}} [IsEmpty Z] (A B : Z.Modules) :
    Nonempty (A ≅ B) := by
  let U (_ : ULift.{u} Empty) : Z.Opens := ⊥
  have top : ⨆ i, U i = ⊤ := top_le_iff.mp fun z => isEmptyElim z
  exact ⟨(exists_iso_of_cover_transitions (L := A) (L' := B) (fun _ _ => True)
    (fun _ _ => Or.inl trivial) U top (fun i => i.down.elim) (fun i => i.down.elim)
    (fun i => i.down.elim) (fun i => i.down.elim) (fun i => i.down.elim)).choose⟩

private theorem onOpen [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
    (normal : normalBase Y) (V : Y.Opens) (d : ℕ) [Flat (π ∣_ V)]
    [LocallyOfFinitePresentation (π ∣_ V)] (rank : ∀ v : V, (π ∣_ V).finrank v = d)
    (line : IsInvertible L) (D : Symbols π L M) :
    Nonempty ((Modules.pullback V.ι).obj M ≅
      normModule (π ∣_ V) d ((Modules.pullback (π ⁻¹ᵁ V).ι).obj L)) := by
  cases isEmpty_or_nonempty V with
  | inl empty =>
    have : IsEmpty (V : Scheme.{u}) := empty
    exact emptyIso _ _
  | inr inhabited =>
    let p := π ∣_ V
    let f := (π ⁻¹ᵁ V).ι
    have sq : IsPullback f p π V.ι := (isPullback_morphismRestrict π V).flip
    have : Surjective p := MorphismProperty.of_isPullback sq inferInstance
    have : Nonempty (π ⁻¹ᵁ V) := by
      obtain ⟨y, hy⟩ := inhabited.some
      obtain ⟨x, hx⟩ := π.surjective y
      exact ⟨⟨x, show π.base x ∈ V from hx.symm ▸ hy⟩⟩
    have : IsIntegral (V : Scheme.{u}) := isIntegral_of_isOpenImmersion V.ι
    have : IsIntegral ((π ⁻¹ᵁ V) : Scheme.{u}) := isIntegral_of_isOpenImmersion f
    have n : normalBase (V : Scheme.{u}) := by
      intro W affine
      have := normal _ (affine.image_of_isOpenImmersion V.ι)
      exact IsIntegrallyClosed.of_equiv (V.ι.appIso W).commRingCatIsoToRingEquiv
    let E := symbols p n ((Modules.pullback f).obj L)
    obtain ⟨α⟩ := baseChange normal line D V.ι p f sq n E
    obtain ⟨β⟩ := determinant n d rank (line.pullback f) E
    exact ⟨α ≪≫ β⟩

end

end NormSymbols

open NormSymbols in
theorem exists_norm_isInvertible_tensor_pullback_normModule_of_isFinite_of_isIntegrallyClosed :
    ∃ Nm : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → X.Modules → Y.Modules,
      ∀ ⦃X Y : Scheme.{u}⦄ (π : X ⟶ Y) [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y],
        (∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) →
        (∀ L : X.Modules, Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible (Nm π L)) ∧
        (∀ L L' : X.Modules, Scheme.Modules.IsInvertible L → Nonempty (L ≅ L') →
          Nonempty (Nm π L ≅ Nm π L')) ∧
        (∀ L L' : X.Modules, Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible L' →
          Nonempty (Nm π (L ⊗ L') ≅ Nm π L ⊗ Nm π L')) ∧
        Nonempty (Nm π (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules) ∧
        (∀ ⦃X' Y' : Scheme.{u}⦄ (g : Y' ⟶ Y) (π' : X' ⟶ Y') (g' : X' ⟶ X), IsPullback g' π' π g →
          ∀ [Flat g] [IsIntegral X'] [IsIntegral Y'],
          (∀ U : Y'.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y', U)) →
          ∀ L : X.Modules, Scheme.Modules.IsInvertible L →
            Nonempty ((Scheme.Modules.pullback g).obj (Nm π L) ≅
              Nm π' ((Scheme.Modules.pullback g').obj L))) ∧
        (∀ (V : Y.Opens) (d : ℕ), Flat (π ∣_ V) → LocallyOfFinitePresentation (π ∣_ V) →
          (∀ y : V, (π ∣_ V).finrank y = d) →
          ∀ L : X.Modules, Scheme.Modules.IsInvertible L →
            Nonempty ((Scheme.Modules.pullback V.ι).obj (Nm π L) ≅
              Scheme.Modules.normModule (π ∣_ V) d ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L)))
                := by
  refine ⟨fun {_ _} π L => lineNorm π L, ?_⟩
  intro X Y π _ _ _ _ normal
  let D := symbols π normal
  refine ⟨?_, ?_, ?_, NormSymbols.unit normal (D _), ?_, ?_⟩
  · intro L line
    exact isInvertible_of_frameCover _ (covers π line) (D L).value (D L).frame
  · intro L P line h
    exact h.elim fun φ => NormSymbols.iso line φ (D L) (D P)
  · intro L P left right
    exact NormSymbols.tensor normal left right (D L) (D P) (D _)
  · intro X' Y' g p f square _ _ _ n L line
    have : IsFinite p := MorphismProperty.of_isPullback square inferInstance
    have : Surjective p := MorphismProperty.of_isPullback square inferInstance
    exact NormSymbols.baseChange normal line (D L) g p f square n (symbols p n _)
  · intro V d _ _ rank L line
    exact onOpen normal V d rank line (D L)

end AlgebraicGeometry.Scheme.Modules
