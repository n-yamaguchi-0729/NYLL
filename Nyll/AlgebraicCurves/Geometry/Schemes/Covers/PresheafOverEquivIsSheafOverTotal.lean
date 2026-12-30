/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Mathlib.AlgebraicGeometry.Group.Affine
public import StacksFrontier.AlgebraicGeometry.Sites.OverOpenSubfunctorGluing

/-! # Extending a sheaf on coefficient algebras

Work directly in the slice over the coefficient spectrum. The affine
basis there is the opposite of the algebra category, so the structure
map stays fixed in every compatibility and amalgamation condition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

namespace RelativeBasis

variable {R : CommRingCat.{u}}

private theorem charts (T : Over (Spec R)) :
    ∃ (ι : Type u) (A : ι → (CommAlgCat.{u} R)ᵒᵖ)
      (f : ∀ i, (algSpec R).obj (A i) ⟶ T),
      Sieve.ofArrows _ f ∈ (zariskiTopology.over (Spec R)) T := by
  let C := T.left.affineOpenCover
  let a (i : C.I₀) : Algebra R (C.X i) := (Spec.preimage (C.f i ≫ T.hom)).hom.toAlgebra
  let B (i : C.I₀) : (CommAlgCat.{u} R)ᵒᵖ :=
    let := a i
    op (CommAlgCat.of R (C.X i))
  let f (i : C.I₀) : (algSpec R).obj (B i) ⟶ T :=
    Over.homMk (C.f i) (Spec.map_preimage (C.f i ≫ T.hom)).symm
  refine ⟨C.I₀, B, f, Stacks.OverGluing.ofArrows_mem_zariskiTopology_over _ f ?_ ?_⟩
  · intro i
    change IsOpenImmersion (C.f i)
    infer_instance
  · exact fun y => C.openCover.exists_eq y

private theorem dense (R : CommRingCat.{u}) :
    (algSpec R).IsCoverDense (zariskiTopology.over (Spec R)) where
  is_cover T := by
    obtain ⟨ι, A, f, hf⟩ := charts T
    refine GrothendieckTopology.superset_covering _ ?_ hf
    intro Y g hg
    obtain ⟨i, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ f g).mp hg
    exact ⟨⟨A i, b, f i, rfl⟩⟩

private abbrev basisTopology (R : CommRingCat.{u}) :=
  (algSpec R).inducedTopology (zariskiTopology.over (Spec R))

private abbrev away (A : CommAlgCat.{u} R) (r : A) :=
  op (CommAlgCat.of R (Localization.Away r))

private abbrev restriction (A : CommAlgCat.{u} R) (r : A) : away A r ⟶ op A :=
  (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (Localization.Away r))).op

/-- A covering sieve on a coefficient algebra contains a finite principal cover. -/
private theorem refine_cover (A : CommAlgCat.{u} R) (S : Sieve (op A))
    (h : S ∈ basisTopology R (op A)) :
    ∃ (n : ℕ) (r : Fin n → A), Ideal.span (Set.range r) = ⊤ ∧ ∀ i, S (restriction A (r i)) := by
  classical
  have full := (algSpec.fullyFaithful (R := R)).full
  have faithful := (algSpec.fullyFaithful (R := R)).faithful
  have density := dense R
  unfold basisTopology at h
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, GrothendieckTopology.mem_over_iff,
    mem_grothendieckTopology_iff] at h
  obtain ⟨C, sub⟩ := h
  let D := S.functorPushforward (algSpec R)
  let E := Sieve.overEquiv _ D
  have lift (r : A) (hr : E ((algSpec R).map (restriction A r)).left) :
      S (restriction A r) := by
    have pre := (Sieve.fullyFaithfulFunctorGaloisCoinsertion (algSpec R) (op A)).u_l_eq S
    rw [← pre]
    have inside := (Sieve.overEquiv_symm_iff E ((algSpec R).map (restriction A r))).mpr hr
    unfold E at inside
    rw [(Sieve.overEquiv _).symm_apply_apply] at inside
    exact inside
  have basis (p : PrimeSpectrum A) : ∃ r : A,
      p ∈ PrimeSpectrum.basicOpen r ∧ S (restriction A r) := by
    obtain ⟨i, z, hz⟩ := C.exists_eq p
    obtain ⟨_, ⟨(r : A), rfl⟩, mem, le⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ Set.range (C.f i) from ⟨z, hz⟩) (C.f i).isOpenEmbedding.isOpen_range
    let j := ((algSpec R).map (restriction A r)).left
    have range : Set.range j ⊆ Set.range (C.f i) := by
      change Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away r))) ⊆ _
      rw [PrimeSpectrum.localization_away_comap_range _ r]
      exact le
    refine ⟨r, mem, lift r ?_⟩
    have eq : IsOpenImmersion.lift (C.f i) j range ≫ C.f i = j :=
      IsOpenImmersion.lift_fac _ _ _
    change E j
    rw [← eq]
    exact E.downward_closed (sub _ _ (Presieve.ofArrows.mk i))
      (IsOpenImmersion.lift (C.f i) j range)
  choose r mem inS using basis
  obtain ⟨t, cover⟩ := (isCompact_univ (X := PrimeSpectrum A)).elim_finite_subcover
    (fun p => (PrimeSpectrum.basicOpen (r p) : Set (PrimeSpectrum A)))
    (fun p => (PrimeSpectrum.basicOpen (r p)).isOpen) (fun p _ => Set.mem_iUnion.mpr ⟨p, mem p⟩)
  let x (i : Fin t.card) := (t.equivFin.symm i).val
  refine ⟨t.card, r ∘ x, PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp ?_, fun i => inS (x i)⟩
  apply top_le_iff.mp
  intro p _
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ p))
  obtain ⟨hq', hp⟩ := Set.mem_iUnion.mp hq
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨q, hq'⟩, ?_⟩
  simpa only [Function.comp_apply, x, Equiv.symm_apply_apply] using! hp

private theorem base_square {A B : CommAlgCat.{u} R} (g : op B ⟶ op A) (r : A) :
    ∃ b : away B (g.unop.hom r) ⟶ away A r,
      b ≫ restriction A r = restriction B (g.unop.hom r) ≫ g := by
  let φ := (IsScalarTower.toAlgHom R B (Localization.Away (g.unop.hom r))).comp g.unop.hom
  have unit : IsUnit (φ r) := IsLocalization.Away.algebraMap_isUnit (g.unop.hom r)
  let ψ : Localization.Away r →ₐ[R] Localization.Away (g.unop.hom r) :=
    IsLocalization.Away.liftAlgHom r (f := φ) unit
  refine ⟨(CommAlgCat.ofHom ψ).op, Quiver.Hom.unop_inj ?_⟩
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  have h := IsLocalization.Away.lift_eq r (S := Localization.Away r) (g := φ.toRingHom) unit x
  exact h

private theorem extend (P : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    (std : ∀ (A : CommAlgCat.{u} R) (n : ℕ) (r : Fin n → A), Ideal.span (Set.range r) = ⊤ →
      Presieve.IsSheafFor P (Presieve.ofArrows (X := op A) (fun i => away A (r i))
        (fun i => restriction A (r i)))) :
    ∃ G : (Over (Spec R))ᵒᵖ ⥤ Type u,
      Presheaf.IsSheaf zariskiTopology G.overTotal ∧ Nonempty (P ≅ (algSpec R).op ⋙ G) := by
  have sh : Presieve.IsSheaf (basisTopology R) P := by
    rintro ⟨A⟩ S h x compatible
    obtain ⟨n, r, span, good⟩ := refine_cover A S h
    obtain ⟨s, localEq, unique⟩ :=
      (Presieve.isSheafFor_arrows_iff _ _).mp (std A n r span)
        (fun i => x _ (good i)) (fun i j _ l k eq => compatible l k (good i) (good j) eq)
    refine ⟨s, ?_, fun t ht => unique t (fun i => ht _ (good i))⟩
    rintro ⟨B⟩ g hg
    have mapped : Ideal.span (Set.range (g.unop.hom ∘ r)) = ⊤ := by
      rw [Set.range_comp]
      change Ideal.span (g.unop.hom.toRingHom '' Set.range r) = ⊤
      rw [← Ideal.map_span, span, Ideal.map_top]
    apply (std B n _ mapped).isSeparatedFor.ext
    rintro _ _ ⟨i⟩
    obtain ⟨b, square⟩ := base_square g (r i)
    have eq := compatible b (restriction B (g.unop.hom (r i))) (good i) hg square
    rw [← localEq i, ← Functor.map_comp_apply, ← op_comp, square, op_comp,
      Functor.map_comp_apply] at eq
    exact eq
  have full := (algSpec.fullyFaithful (R := R)).full
  have faithful := (algSpec.fullyFaithful (R := R)).faithful
  have density := dense R
  have hyper : (algSpec R).IsOneHypercoverDense.{u} (basisTopology R)
      (zariskiTopology.over (Spec R)) :=
    Functor.IsOneHypercoverDense.of_hasPullbacks charts
  let data := Functor.oneHypercoverDenseData.{u} (algSpec R) (basisTopology R)
    (zariskiTopology.over (Spec R))
  let L : Sheaf (basisTopology R) (Type u) := ⟨P, (isSheaf_iff_isSheaf_of_type _ _).mpr sh⟩
  let G := Functor.OneHypercoverDenseData.essSurj.presheaf data L
  have sheaf : Presheaf.IsSheaf (zariskiTopology.over (Spec R)) G :=
    Functor.OneHypercoverDenseData.essSurj.isSheaf data L
  exact ⟨G, (isSheaf_iff_isSheaf_of_type _ _).mpr (G.overTotal_isSheaf zariskiTopology
    ((isSheaf_iff_isSheaf_of_type _ _).mp sheaf)),
    ⟨(Functor.OneHypercoverDenseData.essSurj.compPresheafIso data L).symm⟩⟩

end RelativeBasis

open RelativeBasis

theorem exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away
    (R : Type u) [CommRing R]
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type u)
    (Fmap : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type u) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
      [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (sheaf : ∀ (A : Type u) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
      Ideal.span (Set.range f) = ⊤ →
      ∀ (B : Fin n → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
        [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, F (B i)),
      (∀ (i j : Fin n) (C : Type u) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
          [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
          Fmap _ _ (ρ₁.restrictScalars R) (s i) = Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
      ∃! s₀ : F A, ∀ i, Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i) :
    ∃ (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type u)
      (ev : ∀ (A : Type u) [CommRing A] [Algebra R A],
        F A ≃ G.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))))),
      Presheaf.IsSheaf Scheme.zariskiTopology G.overTotal ∧
      ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
        (φ : A →ₐ[R] B) (s : F A)
        (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R
          A)) =
          Spec.map (CommRingCat.ofHom (algebraMap R B))),
        ev B (Fmap A B φ s) =
          G.map (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
              Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))).op (ev A s) := by
  let P : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u :=
    { obj := fun A => F A.unop.unop
      map := fun g => TypeCat.ofHom (Fmap _ _ g.unop.unop.hom)
      map_id := fun A => TypeCat.homEquiv.injective (funext (Fmap_id A.unop.unop))
      map_comp := fun g h => TypeCat.homEquiv.injective
        (funext (Fmap_comp _ _ _ g.unop.unop.hom h.unop.unop.hom)) }
  have std (A : CommAlgCat.{u} (CommRingCat.of R)) (n : ℕ) (r : Fin n → A)
      (span : Ideal.span (Set.range r) = ⊤) :
      Presieve.IsSheafFor P (Presieve.ofArrows (X := op A) (fun i => away A (r i))
        (fun i => restriction A (r i))) := by
    rw [Presieve.isSheafFor_arrows_iff]
    intro x compatible
    refine sheaf A n r span (fun i => Localization.Away (r i)) x ?_
    intro i j C _ _ _ _ _ l k
    let a := (CommAlgCat.ofHom (l.restrictScalars R)).op
    let b := (CommAlgCat.ofHom (k.restrictScalars R)).op
    refine compatible i j (op (CommAlgCat.of R C)) a b ?_
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    exact fun z => (l.commutes z).trans (k.commutes z).symm
  obtain ⟨G, hg, ⟨e⟩⟩ := RelativeBasis.extend (R := .of R) P std
  refine ⟨G, fun A _ _ => (e.app (op (op (CommAlgCat.of R A)))).toEquiv, hg, ?_⟩
  intro A B _ _ _ _ φ s h
  let g := (CommAlgCat.ofHom φ).op
  have eq : (algSpec (.of R)).map g =
      (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) h :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :=
    Over.OverMorphism.ext rfl
  rw [← eq]
  exact ConcreteCategory.congr_hom (e.hom.naturality g.op) s

end AlgebraicGeometry.Scheme
