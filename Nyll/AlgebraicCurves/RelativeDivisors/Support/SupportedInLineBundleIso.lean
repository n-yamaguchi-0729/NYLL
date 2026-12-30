/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.OfUnitSectionSectionDualApp
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IEqZeroSchemeIdeal
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleTrivialityFiniteFieldScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionDifferenceIdeal

/-! # Support detected by sections after field extension -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open SchemeTheory.Affine.FiniteScheme

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- On a field-valued fibre a closed inclusion of equal lengths is an equality. -/
private theorem eqOfInclusion {k : Type u} [Field k] {X S : Scheme.{u}}
    {c : X ⟶ S} {x : Spec (CommRingCat.of k) ⟶ S} {d : ℕ}
    (D E : RelEffCartierDiv c d x) (le : D.I ≤ E.I) : D = E := by
  let p := D.I.subschemeι ≫ pullback.snd c x
  let q := E.I.subschemeι ≫ pullback.snd c x
  let i := Scheme.IdealSheafData.inclusion le
  have : IsFinite p := D.isFinite
  have : IsFinite q := E.isFinite
  have : IsAffine D.I.subscheme := isAffine_of_isAffineHom p
  have : IsAffine E.I.subscheme := isAffine_of_isAffineHom q
  have baseEq : i ≫ p = q := by
    unfold p i
    rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  let a : Over.mk q ⟶ Over.mk p := Over.homMk i baseEq
  let F : coordinateAlgebra p →ₐ[k] coordinateAlgebra q :=
    ((algΓ (CommRingCat.of k)).map a).unop.hom
  have dim : Module.finrank k (coordinateAlgebra p) = Module.finrank k (coordinateAlgebra q) :=
    (finrank_coordinateAlgebra p).trans ((D.finrank_eq _).trans
      ((E.finrank_eq _).symm.trans (finrank_coordinateAlgebra q).symm))
  have : IsIso i := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := F.toLinearMap)).mpr
      (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  apply RelEffCartierDiv.ext
  have h := Scheme.Hom.ker_comp_of_isIso i D.I.subschemeι
  unfold i at h
  rw [Scheme.IdealSheafData.inclusion_subschemeι, D.I.ker_subschemeι, E.I.ker_subschemeι] at h
  exact h.symm

/-- A section of a line bundle that contains the fibre divisor in its zero locus
can always be replaced by a nonzero such section on a nonempty fibre. -/
private theorem nonzeroWitness {k : Type u} [Field k] {C S : Scheme.{u}}
    {c : C ⟶ S} {x : Spec (CommRingCat.of k) ⟶ S} {r : ℕ}
    (D : RelEffCartierDiv c r x) (b : ↥(Limits.pullback c x)) {L : (pullback c x).Modules}
    (hL : Scheme.Modules.IsInvertible L) (s : 𝟙_ (pullback c x).Modules ⟶ L)
    (le : D.I ≤ Scheme.Modules.zeroSchemeIdeal s) :
    ∃ u : 𝟙_ (pullback c x).Modules ⟶ L, u ≠ 0 ∧ D.I ≤ Scheme.Modules.zeroSchemeIdeal u := by
  by_cases nz : s ≠ 0
  · exact ⟨s, nz, le⟩
  rw [not_ne_iff.mp nz, Scheme.Modules.zeroSchemeIdeal_zero] at le
  have finite := D.isFinite
  rw [bot_unique le] at finite
  have : IsFinite (pullback.snd c x) := by
    let j := (⊥ : (pullback c x).IdealSheafData).subschemeι
    have : IsFinite (inv j ≫ j ≫ pullback.snd c x) := inferInstance
    rwa [IsIso.inv_hom_id_assoc] at this
  obtain ⟨e⟩ := hL.nonempty_iso_unit_of_finite_over_field (pullback.snd c x)
  refine ⟨e.inv, ?_, le.trans bot_le⟩
  intro h
  have : Nontrivial Γ(pullback c x, ⊤) :=
    ((pullback c x).presheaf.germ ⊤ b trivial).hom.domain_nontrivial
  have zero : 𝟙 (𝟙_ (pullback c x).Modules) = 0 := by
    erw [← e.inv_hom_id, h, zero_comp]
  have bad := congrArg (fun u : 𝟙_ (pullback c x).Modules ⟶ 𝟙_ (pullback c x).Modules =>
    u.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) zero
  rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at bad
  exact one_ne_zero (show (1 : Γ(pullback c x, ⊤)) = 0 from bad)

theorem supportedIn_of_lineBundle_iso_of_forall_zeroScheme_supportedIn
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (U : C.Opens)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    {g : ℕ} (D₀ : RelEffCartierDiv c g t) (N : T.Modules) (hN : Scheme.Modules.IsInvertible N)
    (hiso : Nonempty (D₀.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N))
    (hZ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
      (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
        M), σ ≠ 0 →
      ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧ Dx.SupportedIn
        U) :
    D₀.SupportedIn U := by
  obtain ⟨e⟩ := hiso
  have hL : Scheme.Modules.IsInvertible D₀.I.invModule := by
    constructor
    intro b
    obtain ⟨V, mem, ⟨triv⟩⟩ := (hM.tensor (hN.pullback (pullback.snd c t))).exists_trivialization b
    exact ⟨V, mem, ⟨(Scheme.Modules.pullback V.ι).mapIso e ≪≫ triv⟩⟩
  apply (D₀.supportedIn_iff_supportedInLocus_eq_top U).mpr
  apply top_unique
  intro z _
  refine checkOnGeometricPoints (fun y => y ∈ D₀.supportedInLocus U) ?_ z
  intro K _ _ x a
  refine (D₀.supportedIn_pullbackAlong_iff U x rfl).mp ?_ (Set.mem_range_self a)
  let F := mapOnProdOver c (g' := t) x rfl
  let p := pullback.snd c (x ≫ t)
  obtain ⟨triv⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field K _ (hN.pullback x)
  let untwist := Stacks.Cech.pullbackSquareIso x (pullback.snd c t) p F
      (mapOnProdOver_snd c x rfl) N ≪≫
    (Scheme.Modules.pullback p).mapIso triv ≪≫ Scheme.Modules.pullbackUnitIso p
  let compare := (Scheme.Modules.pullback F).mapIso e ≪≫
    Scheme.Modules.pullbackTensorObjIso F M _ ≪≫ (Iso.refl _ ⊗ᵢ untwist) ≪≫ (ρ_ _)
  let s := Scheme.Modules.pullbackUnitHom F D₀.I.invModuleSection ≫ compare.hom
  have le : (D₀.pullbackAlong x rfl).I ≤ Scheme.Modules.zeroSchemeIdeal s := by
    unfold s
    erw [Scheme.Modules.zeroSchemeIdeal_comp_eq_of_retraction _ compare.hom compare.inv
      compare.hom_inv_id, ← hL.comap_zeroSchemeIdeal F D₀.I.invModuleSection]
    exact Scheme.IdealSheafData.comap_mono F (D₀.I.le_zeroSchemeIdeal_invModuleSection hL)
  intro b hb
  obtain ⟨u, nz, vanishes⟩ := nonzeroWitness (D₀.pullbackAlong x rfl) b (hM.pullback F) s le
  obtain ⟨E, ideal, inside⟩ := hZ K x u nz
  rw [← ideal] at vanishes
  exact inside (show b ∈ E.I.support from eqOfInclusion _ E vanishes ▸ hb)

end AlgebraicGeometry.RelEffCartierDiv
