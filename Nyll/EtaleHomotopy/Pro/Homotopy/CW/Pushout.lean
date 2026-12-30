/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Pullback
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Space

/-!
# Mapping out of a realized pushout

A mapping space turns a realized pushout along a simplicial inclusion
into a pullback on points and paths. In particular, compatible homotopies
on the two summands give a homotopy on their union.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

variable {A B D P Z : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D}
  {r : B ⟶ P} {b : D ⟶ P}

/-- Precomposition between compact-open mapping spaces. -/
abbrev pre (Z : TopCat.{u}) (f : A ⟶ B) : C(C(B, Z), C(A, Z)) :=
  compRightContinuousMap Z f.hom

/-- Glue compatible homotopies on the two sides of a topological pushout. -/
theorem glue_homotopy (sq : IsPushout t l r b) {f g : C(P, Z)}
    (H : C(B, C(I, Z))) (K : C(D, C(I, Z)))
    (hH₀ : ∀ x, H x 0 = f (r x)) (hH₁ : ∀ x, H x 1 = g (r x))
    (hK₀ : ∀ y, K y 0 = f (b y)) (hK₁ : ∀ y, K y 1 = g (b y))
    (h : ∀ a s, H (t a) s = K (l a) s) : f.Homotopic g := by
  have w : t ≫ TopCat.ofHom H = l ≫ TopCat.ofHom K :=
    ConcreteCategory.hom_ext _ _ fun a ↦ ContinuousMap.ext (h a)
  let G := sq.desc _ _ w
  have hG (x : B) (s : I) : G (r x) s = H x s :=
    congrArg (fun p : C(I, Z) ↦ p s) (ConcreteCategory.congr_hom (sq.inl_desc _ _ w) x)
  have hG' (y : D) (s : I) : G (b y) s = K y s :=
    congrArg (fun p : C(I, Z) ↦ p s) (ConcreteCategory.congr_hom (sq.inr_desc _ _ w) y)
  refine ⟨⟨⟨fun z ↦ G z.2 z.1, by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := Excision.Space.cases_point sq p
    · exact (hG x _).trans (hH₀ x)
    · exact (hG' y _).trans (hK₀ y)
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := Excision.Space.cases_point sq p
    · exact (hG x _).trans (hH₁ x)
    · exact (hG' y _).trans (hK₁ y)

section Realized

variable {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- Realized pushouts along simplicial monomorphisms give mapping squares. -/
theorem mappingSquare [Mono t] (sq : IsPushout t l r b) (Z : TopCat.{u}) :
    MappingSquare (pre Z (SSet.toTop.map t)) (pre Z (SSet.toTop.map l))
      (pre Z (SSet.toTop.map r)) (pre Z (SSet.toTop.map b)) where
  comm f := ContinuousMap.ext fun x ↦
    congrArg f (ConcreteCategory.congr_hom (sq.map SSet.toTop).w x)
  glue g h w := by
    let F := SSet.toTop
    have w' : F.map t ≫ TopCat.ofHom g = F.map l ≫ TopCat.ofHom h :=
      ConcreteCategory.hom_ext _ _ fun x ↦ DFunLike.congr_fun w x
    let s := sq.map F
    exact ⟨(s.desc _ _ w').hom, ContinuousMap.ext (ConcreteCategory.congr_hom
      (s.inl_desc _ _ w')), ContinuousMap.ext (ConcreteCategory.congr_hom (s.inr_desc _ _ w'))⟩
  paths f g H K h := by
    have hw := glue_homotopy (Z := Z) (f := f) (g := g) (sq.map SSet.toTop)
      (transpose H.toContinuousMap) (transpose K.toContinuousMap)
      (fun x ↦ DFunLike.congr_fun H.source x) (fun x ↦ DFunLike.congr_fun H.target x)
      (fun y ↦ DFunLike.congr_fun K.source y) (fun y ↦ DFunLike.congr_fun K.target y)
      (fun a s ↦ DFunLike.congr_fun (h s) a)
    exact ⟨path hw.some⟩
  lifts := restriction t Z

end Realized

end EtaleHomotopy.CW
