/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TamePGroupProperExtension
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.FiniteFamilyModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationFunctor

/-! # Lifting the characteristic-primary part of a tame special-fibre cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace EtaleFundamentalGroups.Tame

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Over a complete strict local base, a tame Galois p-group cover of the
actual open special fibre extends to a finite étale cover of the whole
proper family. Its restriction to that same open fibre recovers the
specified cover. -/
theorem exists_finiteEtale_lift_of_tame_specialFiber_pGroup
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f]
    {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (s : Spec (.of k) ⟶ Spec (.of R)) (i : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (M : CurveModel k F) (e : M.C ≅ Limits.pullback f s)
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (j : U ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (Z : FiniteEtale U) [IsGalois Z] (hZ : IsTame M.toBase j Z)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hpZ : IsPGroup p (Aut Z)) :
    ∃ V : FiniteEtale X,
      Nonempty ((FiniteEtale.pullback (j ≫ e.hom ≫ pullback.fst f s)).obj V ≅ Z) := by
  obtain ⟨W, ⟨hW⟩⟩ := exists_proper_finiteEtale_extension_of_isTame_isPGroup M j Z hZ p hpZ
  let a := Limits.pullback.fst f s
  let : (FiniteEtale.pullback a).IsEquivalence :=
    pullback_geometricClosedFiber_isEquivalence_of_isAdicComplete R f s i hs
  let : (FiniteEtale.pullback e.hom).IsEquivalence :=
    (MorphismProperty.Over.pullbackIso (@IsFiniteEtale : MorphismProperty Scheme) ⊤
      e.symm).isEquivalence_functor
  obtain ⟨T, ⟨hT⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtale.pullback e.hom) W
  obtain ⟨V, ⟨hV⟩⟩ := Functor.EssSurj.mem_essImage (FiniteEtale.pullback a) T
  let hcomp := finiteEtalePullbackCompObjIso e.hom a (e.hom ≫ a) rfl V
  let hrestrict : (FiniteEtale.pullback (e.hom ≫ a)).obj V ≅ W :=
    hcomp.symm ≪≫ (FiniteEtale.pullback e.hom).mapIso hV ≪≫ hT
  exact ⟨V, ⟨(finiteEtalePullbackCompObjIso j (e.hom ≫ a) _ rfl V).symm ≪≫
    (FiniteEtale.pullback j).mapIso hrestrict ≪≫ hW⟩⟩

end EtaleFundamentalGroups.Tame
