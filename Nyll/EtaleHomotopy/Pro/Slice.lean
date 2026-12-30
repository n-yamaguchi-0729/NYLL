/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cofinality

/-!
# Refinement and slice categories

Passing to the slice over a stage is cofinal. The same holds when
comparing the slices of two stages related by a refinement. These
comparisons are used for continuous cohomology with local coefficients.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable {I : Type w'} [Category.{t'} I] {i j : I}

/-- Postcomposition by a refinement is initial between the slices of a
cofiltered category. -/
theorem initial_overMap [IsCofiltered I] (a : j ⟶ i) : (Over.map a).Initial :=
  Functor.initial_comp (Over.iteratedSliceEquiv (Over.mk a)).inverse
    (Over.forget (Over.mk a))

/-- Postcomposition between slices commutes with taking the image under
the diagram, up to the canonical isomorphism given by preservation of
composition. -/
def overMapPostIso (F : I ⥤ C) (a : j ⟶ i) :
    Over.map a ⋙ Over.post F ≅ Over.post F ⋙ Over.map (F.map a) :=
  NatIso.ofComponents (fun U ↦
    Over.isoMk (Iso.refl (F.obj U.left)) (by
      change 𝟙 _ ≫ F.map U.hom ≫ F.map a = F.map (U.hom ≫ a)
      rw [Category.id_comp, F.map_comp]))
    fun {_ _} f ↦ by
      apply Over.OverMorphism.ext
      change F.map f.left ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.left
      rw [Category.id_comp, Category.comp_id]

/-- The subsystem consisting of refinements of a specified stage is
canonically isomorphic to the whole pro-object whenever the index
universes agree. -/
noncomputable def sliceIso (X : Pro.{w, w} C) (i : X.I) :
    X ≅ X.reindex (Over.forget i) :=
  X.reindexIso (Over.forget i)

end EtaleHomotopy.Pro
