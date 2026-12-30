/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPInjRelPicardPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseFacesPullbackCubeIff
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackMapIsoUnitPullbackIso
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Finite stages of a line bundle trivialized along a section

A single approximation works for a product over an affine chart and for a cube.
The comparison is stated for every map with the prescribed projections. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.SectionModel

open LFP

variable {R B : Type} [CommRing R] [CommRing B] {C T D V : Scheme.{0}}
  {c : C ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)} {d : D ⟶ Spec (.of B)} {v : V ⟶ Spec (.of B)}
  {ε : SchemeHomOver (𝟙 _) c} {η : SchemeHomOver (𝟙 _) d}
  {σ : Spec (.of R) ⟶ Spec (.of B)} {a : C ⟶ D} {u : T ⟶ V}

/-- The base change map between the two fibre products. -/
noncomputable abbrev prodMap (h : IsPullback a c d σ) (k : IsPullback u t v σ) :=
  pullback.map c t d v a u σ h.w.symm k.w.symm

/-- Base change of the section used for rigidification. -/
noncomputable abbrev atSection (η : SchemeHomOver (𝟙 _) d) (v : V ⟶ Spec (.of B))
    (σ : Spec (.of R) ⟶ Spec (.of B)) :=
  pullback.map v σ (prodStr d v) σ (rigSection d v η) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, prodStr, ← Category.assoc, rigSection, pullback.lift_fst,
      Category.assoc, η.property, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])

theorem sectionSquare (h : IsPullback a c d σ) (k : IsPullback u t v σ)
    (point : ε.val ≫ a = σ ≫ η.val) :
    rigSection c t ε ≫ (h.pullbackMap_of_baseChange k).isoPullback.hom =
      k.isoPullback.hom ≫ atSection η v σ := by
  have first : rigSection c t ε ≫ prodMap h k = u ≫ rigSection d v η := by
    apply pullback.hom_ext
    · simp only [prodMap, pullback.map, rigSection, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, point]
      rw [← Category.assoc u v, k.w, Category.assoc]
    · simp only [prodMap, pullback.map, rigSection, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc,
      atSection, pullback.map, pullback.lift_fst, ← Category.assoc, k.isoPullback_hom_fst]
    exact first
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc,
      atSection, pullback.map, pullback.lift_snd, Category.comp_id, k.isoPullback_hom_snd]
    rw [rigSection, pullback.lift_fst_assoc, Category.assoc, ε.property, Category.comp_id]

theorem ofStage (h : IsPullback a c d σ) (k : IsPullback u t v σ)
    (point : ε.val ≫ a = σ ≫ η.val)
    (N : (pullback (prodStr d v) σ).Modules) (line : Scheme.Modules.IsInvertible N)
    (along : Nonempty ((Scheme.Modules.pullback (atSection η v σ)).obj N ≅ 𝟙_ _)) :
    ∃ M : RigidifiedLineBundle c ε t, M.L =
      (Scheme.Modules.pullback (h.pullbackMap_of_baseChange k).isoPullback.hom).obj N := by
  obtain ⟨e⟩ := along
  let p := (h.pullbackMap_of_baseChange k).isoPullback.hom
  let q := k.isoPullback.hom
  refine ⟨⟨_, line.pullback p, ⟨?_⟩⟩, rfl⟩
  exact (Stacks.Modules.pullbackSquareIso (atSection η v σ) (rigSection c t ε) p q
    (sectionSquare h k point).symm).app N ≪≫
    (Scheme.Modules.pullback q).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso q

theorem finiteStage (i : FGSubalgebra ℤ R)
    {D V : Scheme.{0}} {d : D ⟶ Spec (.of ↥i.val)} {v : V ⟶ Spec (.of ↥i.val)}
    [QuasiCompact (prodStr d v)] [QuasiSeparated (prodStr d v)]
    [QuasiCompact v] [QuasiSeparated v]
    {a : C ⟶ D} {u : T ⟶ V} {η : SchemeHomOver (𝟙 _) d}
    (h : IsPullback a c d (Spec.map (CommRingCat.ofHom (inclusionAt ℤ R i))))
    (k : IsPullback u t v (Spec.map (CommRingCat.ofHom (inclusionAt ℤ R i))))
    (point : ε.val ≫ a = Spec.map (CommRingCat.ofHom (inclusionAt ℤ R i)) ≫ η.val)
    (M : RigidifiedLineBundle c ε t) :
    ∃ (j : FGSubalgebra ℤ R) (ij : i ≤ j),
      let b := Spec.map (CommRingCat.ofHom (transition ℤ R i j ij))
      ∃ N : (pullback (prodStr d v) b).Modules, Scheme.Modules.IsInvertible N ∧
        Nonempty ((Scheme.Modules.pullback (atSection η v b)).obj N ≅ 𝟙_ _) ∧
        ∀ r : pullback c t ⟶ pullback (prodStr d v) b,
          r ≫ pullback.fst _ _ = prodMap h k →
          r ≫ pullback.snd _ _ = prodStr c t ≫ Spec.map (CommRingCat.ofHom (inclusionAt ℤ R j)) →
          Nonempty (M.L ≅ (Scheme.Modules.pullback r).obj N) := by
  let s := rigSection d v η
  have hs : s ≫ prodStr d v = v := by
    unfold s
    rw [prodStr, rigSection, pullback.lift_fst_assoc, Category.assoc, η.property, Category.comp_id]
  let b := Spec.map (CommRingCat.ofHom (inclusionAt ℤ R i))
  let e := (h.pullbackMap_of_baseChange k).isoPullback
  let f := k.isoPullback
  let N := (Scheme.Modules.pullback e.inv).obj M.L
  have sq : atSection η v b ≫ e.inv = f.inv ≫ rigSection c t ε := by
    rw [← cancel_epi f.hom, ← Category.assoc, ← sectionSquare h k point, Category.assoc]
    rw [show (h.pullbackMap_of_baseChange k).isoPullback.hom ≫ e.inv = 𝟙 _ from e.hom_inv_id,
      Category.comp_id, f.hom_inv_id_assoc]
  have along : Nonempty ((Scheme.Modules.pullback (atSection η v b)).obj N ≅ 𝟙_ _) := by
    obtain ⟨triv⟩ := M.rigidified
    exact ⟨(Stacks.Modules.pullbackSquareIso (rigSection c t ε) (atSection η v b) e.inv f.inv
      sq.symm).app M.L ≪≫ (Scheme.Modules.pullback f.inv).mapIso triv ≪≫
      Scheme.Modules.pullbackUnitIso f.inv⟩
  obtain ⟨j, ij, P, line, trivialization, compare⟩ :=
    Scheme.Modules.exists_isInvertible_pullback_map_iso_unit_nonempty_pullback_iso_of_isDirectLimit
      (transition ℤ R) (inclusionAt ℤ R) (stagesExhaust ℤ R) i (prodStr d v) v s hs N
      (M.isInvertible.pullback e.inv) along
  refine ⟨j, ij, P, line, trivialization, ?_⟩
  intro r fst snd
  obtain ⟨iso⟩ := compare (e.inv ≫ r)
    ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) fst).trans
      (h.pullbackMap_of_baseChange k).isoPullback_inv_fst))
    (by
      rw [Category.assoc, snd, ← Category.assoc]
      exact congrArg (· ≫ Spec.map (CommRingCat.ofHom (inclusionAt ℤ R j)))
        (h.pullbackMap_of_baseChange k).isoPullback_inv_snd)
  exact ⟨((Scheme.Modules.pullbackId _).app M.L).symm ≪≫
    Scheme.Modules.pullbackAlongFactorizationIso _ e.hom e.inv e.hom_inv_id M.L ≪≫
    (Scheme.Modules.pullback e.hom).mapIso iso.symm ≪≫
    (Scheme.Modules.pullbackAlongFactorizationIso r e.hom (e.inv ≫ r)
      (e.hom_inv_id_assoc _) P).symm⟩

theorem prodMap_comp {K : Type} [CommRing K] {D' V' : Scheme.{0}}
    {d' : D' ⟶ Spec (.of K)} {v' : V' ⟶ Spec (.of K)}
    {b : Spec (.of R) ⟶ Spec (.of K)} {r : Spec (.of K) ⟶ Spec (.of B)}
    {p : C ⟶ D'} {q : T ⟶ V'} {m : D' ⟶ D} {n : V' ⟶ V}
    (h : IsPullback a c d σ) (k : IsPullback u t v σ)
    (hp : IsPullback p c d' b) (hq : IsPullback q t v' b)
    (hm : IsPullback m d' d r) (hn : IsPullback n v' v r)
    (l : p ≫ m = a) (j : q ≫ n = u) :
    prodMap hp hq ≫ prodMap hm hn = prodMap h k := by
  apply pullback.hom_ext <;>
    simp only [prodMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, l, j]

end AlgebraicGeometry.RelPicard.SectionModel
