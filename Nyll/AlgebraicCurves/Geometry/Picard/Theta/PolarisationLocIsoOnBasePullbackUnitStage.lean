/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoPullbackIsoPullback
public import Nyll.SchemeTheory.Descent.DirectLimitAffineOpens
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! Descent of local triviality to a finite stage of a direct limit. -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Polarisation

namespace UnitNeighbourhood

variable {X Y B D : Scheme.{u}} (f : X ⟶ Y) (N : X.Modules)

/-- Every family whose parameter lies in the open has trivial inverse image. -/
def Works (b : B ⟶ Y) (U : B.Opens) : Prop :=
  ∀ {Z : Scheme.{u}} (a : Z ⟶ X) (t : Z ⟶ B), a ≫ f = t ≫ b →
    (∀ z, t z ∈ U) → Nonempty ((Scheme.Modules.pullback a).obj N ≅ 𝟙_ _)

theorem restrict {b : B ⟶ Y} {U : B.Opens} (h : Works f N b U)
    (d : D ⟶ B) {r : D ⟶ Y} (eq : d ≫ b = r) : Works f N r (d ⁻¹ᵁ U) := by
  intro Z a t w inside
  exact h a (t ≫ d) (by rw [Category.assoc, eq, w]) inside

theorem test {b : B ⟶ Y} {U : B.Opens} :
    Works f N b U ↔
      Nonempty ((Scheme.Modules.pullback (pullback.snd f b ⁻¹ᵁ U).ι).obj
        ((Scheme.Modules.pullback (pullback.fst f b)).obj N) ≅
        (Scheme.Modules.pullback (pullback.snd f b ⁻¹ᵁ U).ι).obj (𝟙_ _)) := by
  let V := pullback.snd f b ⁻¹ᵁ U
  constructor
  · intro h
    obtain ⟨e⟩ := h (V.ι ≫ pullback.fst f b) (V.ι ≫ pullback.snd f b)
      (by rw [Category.assoc, pullback.condition, Category.assoc]) (fun z => z.property)
    exact ⟨(Scheme.Modules.pullbackComp _ _).app N ≪≫ e ≪≫ (Scheme.Modules.pullbackUnitIso _).symm⟩
  · rintro ⟨e⟩ Z a t eq mem
    let p := pullback.lift a t eq
    have sub : Set.range p ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change pullback.snd f b (p z) ∈ U
      simp only [← Scheme.Hom.comp_apply, p, pullback.lift_snd]
      exact mem z
    let l := IsOpenImmersion.lift V.ι p sub
    have w : l ≫ V.ι ≫ pullback.fst f b = a := by
      simp only [← Category.assoc, l, IsOpenImmersion.lift_fac, p, pullback.lift_fst]
    let i := ((Scheme.Modules.pullbackComp V.ι (pullback.fst f b)).app N).symm ≪≫ e ≪≫
      Scheme.Modules.pullbackUnitIso V.ι
    exact ⟨Scheme.Modules.pullbackAlongFactorizationIso a l _ w N ≪≫
      (Scheme.Modules.pullback l).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso l⟩

/-- A single isomorphism on the space over the open suffices after base change. -/
theorem extend {b : B ⟶ Y} {U : B.Opens} (d : D ⟶ B) (r : D ⟶ Y) (eq : d ≫ b = r)
    (V : (pullback f b).Opens) (hv : V = pullback.snd f b ⁻¹ᵁ U)
    (h : Nonempty ((Scheme.Modules.pullback (pullback.fst (V.ι ≫ pullback.snd f b) d)).obj
      ((Scheme.Modules.pullback (V.ι ≫ pullback.fst f b)).obj N) ≅
      (Scheme.Modules.pullback (pullback.fst (V.ι ≫ pullback.snd f b) d)).obj (𝟙_ _))) :
    Works f N r (d ⁻¹ᵁ U) := by
  intro Z a t w mem
  let p := pullback.lift a (t ≫ d) (by rw [Category.assoc, eq, w] : a ≫ f = (t ≫ d) ≫ b)
  have sub : Set.range p ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, hv]
    rintro _ ⟨z, rfl⟩
    change pullback.snd f b (p z) ∈ U
    simp only [← Scheme.Hom.comp_apply, p, pullback.lift_snd]
    exact mem z
  let l := IsOpenImmersion.lift V.ι p sub
  have fac : l ≫ V.ι = p := IsOpenImmersion.lift_fac _ _ _
  let m := pullback.lift l t (by simp only [← Category.assoc, fac, p, pullback.lift_snd] :
    l ≫ V.ι ≫ pullback.snd f b = t ≫ d)
  let q := pullback.fst (V.ι ≫ pullback.snd f b) d
  have comp : m ≫ q ≫ V.ι ≫ pullback.fst f b = a := by
    simp only [← Category.assoc, m, q, pullback.lift_fst, ← Category.assoc, fac, p,
      pullback.lift_fst]
  obtain ⟨e⟩ := h
  let i := ((Scheme.Modules.pullbackComp q (V.ι ≫ pullback.fst f b)).app N).symm ≪≫ e ≪≫
    Scheme.Modules.pullbackUnitIso q
  exact ⟨Scheme.Modules.pullbackAlongFactorizationIso a m _ comp N ≪≫
    (Scheme.Modules.pullback m).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso m⟩

end UnitNeighbourhood

open UnitNeighbourhood

theorem exists_locIsoOnBase_pullback_unit_stage_of_locIsoOnBase_pullback_unit_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    (N : X.Modules) (hN : Scheme.Modules.IsInvertible N)
    (h : LocIsoOnBase (Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))))
      ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))))).obj
        N)
      (𝟙_ ((Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules))) :
    ∃ (k : ι) (hik : i ≤ k),
      LocIsoOnBase (Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i k hik))))
        ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i k
          hik))))).obj N)
        (𝟙_ ((Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i k hik)))).Modules)) := by
  classical
  let B (j : ι) := Spec (.of (G j))
  let b (j : ι) : Spec (.of R) ⟶ B j := Spec.map (CommRingCat.ofHom (g j))
  let d (j k : ι) (jk : j ≤ k) : B k ⟶ B j := Spec.map (CommRingCat.ofHom (φ j k jk))
  have chain (j k : ι) (jk : j ≤ k) : b k ≫ d j k jk = b j := by
    have eq : (g k).comp (φ j k jk) = g j := RingHom.ext fun x => hR.commutes j k jk x
    dsimp only [b, d]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eq]
  have step (j k l : ι) (jk : j ≤ k) (kl : k ≤ l) :
      d k l kl ≫ d j k jk = d j l (jk.trans kl) := by
    have eq : (φ k l kl).comp (φ j k jk) = φ j l (jk.trans kl) :=
      RingHom.ext fun x => DirectedSystem.map_map (f := fun a b h => ⇑(φ a b h)) jk kl x
    dsimp only [d]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eq]
  have neighbourhood (x : Spec (.of R)) :
      ∃ (k : ι) (ik : i ≤ k) (U : (B k).Opens), b k x ∈ U ∧ Works fX N (d i k ik) U := by
    obtain ⟨W, hx, iso⟩ := h x
    obtain ⟨_, ⟨r, rfl⟩, mem, sub⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hx W.isOpen
    obtain ⟨l, y, hy⟩ := hR.covers r
    obtain ⟨j, ij, lj⟩ := exists_ge_ge i l
    let U : (B j).Opens := PrimeSpectrum.basicOpen (φ l j lj y)
    have atLimit (z : Spec (.of R)) : b j z ∈ U ↔ z ∈ PrimeSpectrum.basicOpen r := by
      change g j (φ l j lj y) ∉ z.asIdeal ↔ r ∉ z.asIdeal
      rw [hR.commutes, hy]
    let p := pullback.snd fX (d i j ij)
    let V := p ⁻¹ᵁ U
    let q := V.ι ≫ p
    let a := V.ι ≫ pullback.fst fX (d i j ij)
    have : CompactSpace (V : Scheme.{u}) := isCompact_iff_compactSpace.mp
      (p.isCompact_preimage (PrimeSpectrum.isCompact_basicOpen (φ l j lj y)))
    have : QuasiCompact q := quasiCompact_of_compactSpace q
    have : QuasiSeparated q := inferInstance
    let m := pullback.fst q (b j)
    let t := pullback.snd q (b j)
    have eq : (m ≫ a) ≫ fX = t ≫ b i := by
      have comm : a ≫ fX = q ≫ d i j ij := by
        simp only [a, q, p, Category.assoc, pullback.condition]
      rw [Category.assoc, comm, ← Category.assoc, show m ≫ q = t ≫ b j from pullback.condition,
        Category.assoc, chain]
    have inside (z) : t z ∈ W := by
      apply sub
      apply (atLimit _).mp
      rw [← Scheme.Hom.comp_apply, show t ≫ b j = m ≫ q from pullback.condition.symm]
      exact (m z).property
    obtain ⟨e⟩ := (test fX N (b := b i) (U := W)).mpr iso (m ≫ a) t eq inside
    obtain ⟨k, jk, lifted⟩ :=
      Scheme.Modules.exists_nonempty_iso_pullback_of_nonempty_iso_pullback_of_isDirectLimit
        φ g hR j q _ _ (hN.pullback a) (Scheme.Modules.IsInvertible.unit _)
        ⟨(Scheme.Modules.pullbackComp m a).app N ≪≫ e ≪≫ (Scheme.Modules.pullbackUnitIso m).symm⟩
    refine ⟨k, ij.trans jk, d j k jk ⁻¹ᵁ U, ?_,
      UnitNeighbourhood.extend fX N (d j k jk) _ (step i j k ij jk) V rfl lifted⟩
    change d j k jk (b k x) ∈ U
    rw [← Scheme.Hom.comp_apply, chain]
    exact (atLimit _).mpr mem
  choose j ij U mem good using neighbourhood
  obtain ⟨F, covers⟩ := (isCompact_univ (X := ↥(Spec (.of R)))).elim_finite_subcover
    (fun x => ((b (j x) ⁻¹ᵁ U x) : Set ↥(Spec (.of R))))
    (fun x => (b (j x) ⁻¹ᵁ U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  obtain ⟨k, bound⟩ := Finset.exists_le (insert i (F.image j))
  have ik := bound i (Finset.mem_insert_self _ _)
  have le (x : ↥F) := bound (j x.val) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem j x.property))
  let W (x : ↥F) := d (j x.val) k (le x) ⁻¹ᵁ U x.val
  have full (y : Spec (.of R)) : b k y ∈ (⨆ x, W x) := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (covers (Set.mem_univ y))
    obtain ⟨inF, hy⟩ := Set.mem_iUnion.mp hx
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, inF⟩, ?_⟩
    change d (j x) k (le ⟨x, inF⟩) (b k y) ∈ U x
    rw [← Scheme.Hom.comp_apply, chain]
    exact hy
  obtain ⟨l, kl, hit⟩ := exists_forall_specMap_base_mem_of_isDirectLimit φ g hR k (⨆ x, W x) full
  refine ⟨l, ik.trans kl, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (hit y)
  have atK : Works fX N (d i k ik) (W x) :=
    UnitNeighbourhood.restrict fX N (good x.val) _ (step i (j x.val) k (ij x.val) (le x))
  have atL : Works fX N (d i l (ik.trans kl)) (d k l kl ⁻¹ᵁ W x) :=
    UnitNeighbourhood.restrict fX N atK _ (step i k l ik kl)
  exact ⟨d k l kl ⁻¹ᵁ W x, hx, (test fX N).mp atL⟩

end AlgebraicGeometry.Polarisation
