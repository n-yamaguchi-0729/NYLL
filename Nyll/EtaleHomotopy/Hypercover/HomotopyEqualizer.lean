/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Homotopy
public import Nyll.EtaleHomotopy.Hypercover.PathEndpoints

/-!
# A special refinement making two maps homotopic

Friedlander, *Étale homotopy of simplicial schemes*, proof of Proposition 3.4.
Pulling the path scheme back along two maps of hypercovers gives a hypercover
special over their source and a specified homotopy after refinement. The
parallel maps may lie over an arbitrary common base morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Hypercover

variable {X Y : Scheme.{u}} {U : Hypercover X} {V : Hypercover Y} {f : X ⟶ Y}
  (φ ψ : U.Hom V f)

/-- The pullback of the path scheme along the pair of parallel morphisms. -/
def homotopyEqualizer : Hypercover X :=
  fiberProduct (U := U) (V := V.pathObject) (W := V.product V)
    (pair V V φ ψ) V.pathEndpoints V.isSpecial_pathEndpoints

/-- The projection from the homotopy equalizer to the original source. -/
def equalizerMap : (homotopyEqualizer φ ψ).Hom U (𝟙 X) :=
  EtaleDiagram.fiberFst (pair V V φ ψ) V.pathEndpoints

/-- The path between the composites. -/
def equalizerPath : (homotopyEqualizer φ ψ).toEtaleDiagram.Hom V.path f :=
  EtaleDiagram.fiberSnd (pair V V φ ψ) V.pathEndpoints

/-- The projection to the source is special. -/
theorem isSpecial_equalizerMap : (equalizerMap φ ψ).IsSpecial :=
  EtaleDiagram.isSpecial_fiberFst _ _ V.isSpecial_pathEndpoints

/-- The degreewise path records the images of the simplex under both maps. -/
@[reassoc]
theorem equalizer_condition (n : ℕ) :
    (equalizerMap φ ψ).app n trivial ≫ (pair V V φ ψ).app n trivial =
      (equalizerPath φ ψ).app n trivial ≫ V.pathEndpoints.app n trivial :=
  (EtaleDiagram.isPullback_fiber (pair V V φ ψ) V.pathEndpoints n trivial).w

/-- The path construction gives a homotopy over the common base map. -/
def equalizerHomotopy : EtaleDiagram.Homotopy ((equalizerMap φ ψ).comp φ)
    ((equalizerMap φ ψ).comp ψ) where
  app n a := (equalizerPath φ ψ).app n trivial ≫ V.pathEval n a
  w n a := by rw [Category.assoc, EtaleDiagram.pathEval_π, EtaleDiagram.Hom.w, Category.id_comp]
  naturality b a := by
    rw [EtaleDiagram.Hom.naturality_assoc, EtaleDiagram.path_naturality, Category.assoc]
  zero n := by
    have e := equalizer_condition_assoc φ ψ n ((fst V V).app n trivial)
    rw [pair_fst, pathEndpoints, pair_fst] at e
    exact e.symm
  one n := by
    have e := equalizer_condition_assoc φ ψ n ((snd V V).app n trivial)
    rw [pair_snd, pathEndpoints, pair_snd] at e
    exact e.symm

/-- Any parallel maps of hypercovers become simplicially homotopic after a special
refinement. No separation, finiteness, or noetherianity is needed. -/
theorem exists_special_homotopy_equalizer :
    ∃ (H : Hypercover X) (h : H.Hom U (𝟙 X)), h.IsSpecial ∧
      Nonempty (EtaleDiagram.Homotopy (h.comp φ) (h.comp ψ)) :=
  ⟨homotopyEqualizer φ ψ, equalizerMap φ ψ, isSpecial_equalizerMap φ ψ, ⟨equalizerHomotopy φ ψ⟩⟩

end Hypercover

end EtaleHomotopy
