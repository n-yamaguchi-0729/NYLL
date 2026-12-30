/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Order.DirectedInverseSystem
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackIsoInvertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoPullbackIsoPullback

import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional

/-! # Spreading out a line with trivial restriction -/

@[expose] public section

universe u

open AlgebraicGeometry.LimitDescent

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.SectionDirectLimit

section

variable {P X S : Scheme.{u}} {p : P ⟶ S} {x : X ⟶ S} {s : X ⟶ P} (hs : s ≫ p = x)

private noncomputable def along {A : Scheme.{u}} (a : A ⟶ S) :
    Limits.pullback x a ⟶ Limits.pullback p a :=
  Limits.pullback.map x a p a s (𝟙 _) (𝟙 _)
    (by rw [hs, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])

private theorem naturalAlong {A B : Scheme.{u}} (a : A ⟶ S) (b : B ⟶ S)
    (d : A ⟶ B) (w : d ≫ b = a) :
    Limits.pullback.lift (Limits.pullback.fst x a) (Limits.pullback.snd x a ≫ d)
        (by rw [Category.assoc, w, Limits.pullback.condition]) ≫ along hs b =
      along hs a ≫ Limits.pullback.lift (Limits.pullback.fst p a) (Limits.pullback.snd p a ≫ d)
        (by rw [Category.assoc, w, Limits.pullback.condition]) := by
  have fst {Y : Scheme.{u}} (f : Y ⟶ S) :
      along hs f ≫ Limits.pullback.fst p f = Limits.pullback.fst x f ≫ s :=
    Limits.pullback.lift_fst _ _ _
  have snd {Y : Scheme.{u}} (f : Y ⟶ S) :
      along hs f ≫ Limits.pullback.snd p f = Limits.pullback.snd x f :=
    (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Category.assoc (along hs a), fst, Limits.pullback.lift_fst, fst,
      ← Category.assoc,
      Limits.pullback.lift_fst]
  · rw [Category.assoc, Category.assoc (along hs a), snd, Limits.pullback.lift_snd,
      Limits.pullback.lift_snd,
      ← Category.assoc, snd]

end

private theorem unitStage {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (C : Cone D) (limit : IsLimit C) (j : I) (M : (D.obj j).Modules) (h : IsInvertible M)
    (t : Nonempty ((Modules.pullback (C.π.app j)).obj M ≅ 𝟙_ C.pt.Modules)) :
    ∃ (k : I) (u : k ⟶ j), Nonempty ((Modules.pullback (D.map u)).obj M ≅
      𝟙_ (D.obj k).Modules) := by
  obtain ⟨k, u, ⟨v⟩⟩ := Stacks.AlgebraicGeometry.ModuleLimits.exists_iso_pullback_of_isLimit
    D C limit j M _
    (Stacks.ModuleDescent.isFinitePresentation_of_isInvertible _ M h.stacksLine)
    (Stacks.ModuleDescent.isFinitePresentation_of_isInvertible _ _ (IsInvertible.unit _).stacksLine)
    (t.map fun e => e ≪≫ (pullbackUnitIso _).symm)
  exact ⟨k, u, ⟨v ≪≫ pullbackUnitIso _⟩⟩

theorem exists_isInvertible_pullback_map_iso_unit_nonempty_pullback_iso_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {P X : Scheme.{u}} (fP : P ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fP]
      [QuasiSeparated fP]
    (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    (s : X ⟶ P) (hs : s ≫ fP = fX)
    (𝓛 : (Limits.pullback fP (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 :
      Scheme.Modules.IsInvertible 𝓛)
    (htriv : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.map fX (Spec.map (CommRingCat.ofHom (g i))) fP (Spec.map
          (CommRingCat.ofHom (g i))) s (𝟙 _) (𝟙 _)
          (by rw [hs, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]))).obj 𝓛 ≅
      SheafOfModules.unit (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).ringCatSheaf)) :
    ∃ (k : ι) (hik : i ≤ k) (𝓛k : (Limits.pullback fP (Spec.map (CommRingCat.ofHom (φ i k
      hik)))).Modules),
      Scheme.Modules.IsInvertible 𝓛k ∧
      Nonempty ((Scheme.Modules.pullback
          (Limits.pullback.map fX (Spec.map (CommRingCat.ofHom (φ i k hik))) fP (Spec.map
            (CommRingCat.ofHom (φ i k hik))) s (𝟙 _) (𝟙 _)
            (by rw [hs, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]))).obj 𝓛k ≅
        SheafOfModules.unit (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i k
          hik)))).ringCatSheaf) ∧
      ∀ c : Limits.pullback fP (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fP (Spec.map
        (CommRingCat.ofHom (φ i k hik))),
        c ≫ Limits.pullback.fst fP (Spec.map (CommRingCat.ofHom (φ i k hik))) = Limits.pullback.fst
          fP (Spec.map (CommRingCat.ofHom (g i))) →
        c ≫ Limits.pullback.snd fP (Spec.map (CommRingCat.ofHom (φ i k hik))) =
          Limits.pullback.snd fP (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom
            (g k)) →
        Nonempty ((Scheme.Modules.pullback c).obj 𝓛k ≅ 𝓛) := by
  obtain ⟨l, hl, L, line, desc⟩ :=
    exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit φ g hR i fP 𝓛 h𝓛
  let D := specDiagram φ
  let B := specCone φ g hR
  let A := bcDiagram D (op i) (Over.mk fX)
  let C := bcCone D B (op i) (Over.mk fX)
  let T := bcDiagram D (op i) (Over.mk fP)
  let E := bcCone D B (op i) (Over.mk fP)
  let j : Over (op i) := Over.mk (homOfLE hl).op
  let b := D.map j.hom
  let a := B.π.app (op i)
  obtain ⟨e⟩ := desc (E.π.app j) (bcπ_fst D B (op i) (Over.mk fP) j)
    (bcπ_snd D B (op i) (Over.mk fP) j)
  have trivial : Nonempty ((Modules.pullback (C.π.app j)).obj
      ((Modules.pullback (along hs b)).obj L) ≅ 𝟙_ C.pt.Modules) :=
    htriv.map fun t => Stacks.Cech.pullbackSquareIso (E.π.app j) (along hs b) (along hs a)
      (C.π.app j)
      (naturalAlong hs a b _ (B.w j.hom)) L ≪≫ (Modules.pullback (along hs a)).mapIso e ≪≫ t
  have transitions : ∀ {r t : Over (op i)} (f : r ⟶ t), IsAffineHom (A.map f) :=
    fun f => isAffineHom_bcDiagram_map D (op i) (Over.mk fX) f
  have cp : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  have qs : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have compact : ∀ j, CompactSpace (A.obj j) :=
    @compactSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance cp
  have separated : ∀ j, QuasiSeparatedSpace (A.obj j) :=
    @quasiSeparatedSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance qs
  obtain ⟨k, u, ⟨frame⟩⟩ := unitStage A C
    (isLimitBcCone D B (op i) (Over.mk fX) (isLimitSpecCone φ g hR)) j _
      (line.pullback (along hs b)) trivial
  refine ⟨k.left.unop, leOfHom k.hom.unop, _, line.pullback (T.map u), ?_, ?_⟩
  · have w : D.map u.left ≫ b = D.map k.hom := by unfold b; rw [← D.map_comp, Over.w]
    exact ⟨(Stacks.Cech.pullbackSquareIso (T.map u) (along hs b) (along hs (D.map k.hom)) (A.map u)
      (naturalAlong hs _ _ _ w) L).symm ≪≫ frame⟩
  · intro c fst snd
    have eq : c = E.π.app k := Limits.pullback.hom_ext
      (fst.trans (bcπ_fst D B (op i) (Over.mk fP) k).symm)
      (snd.trans (bcπ_snd D B (op i) (Over.mk fP) k).symm)
    exact ⟨(pullbackComp c (T.map u)).app L ≪≫
      (pullbackCongr (show c ≫ T.map u = E.π.app j by rw [eq]; exact E.w u)).app L ≪≫ e⟩

end AlgebraicGeometry.Scheme.Modules
