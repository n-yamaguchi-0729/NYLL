/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.HomotopyEqualizer
public import Nyll.EtaleHomotopy.Hypercover.SimplicialProduct
public import Nyll.EtaleHomotopy.Hypercover.PathFunctor

/-!
# Homotopy equalizers over simplicial schemes

The paths in each row are functorial in the base direction. Consequently
the special refinements constructed over schemes assemble into a single
special refinement over a simplicial scheme, as in Proposition 3.4 of
Friedlander, *Étale homotopy of simplicial schemes*.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} (U V : SimplicialHypercover Y)

/-- The horizontal action with each row explicitly viewed as a product. -/
abbrev productMap {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    ((U.row s).product (V.row s)).Hom ((U.row t).product (V.row t)) (Y.map a) :=
  (U.product V).map a

@[reassoc]
theorem product_map_fst {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ) :
    (productMap U V a).app n trivial ≫
      (Hypercover.fst (U.row t) (V.row t)).app n trivial =
        (Hypercover.fst (U.row s) (V.row s)).app n trivial ≫ (U.map a).app n trivial :=
  (U.fst V).naturality a n

@[reassoc]
theorem product_map_snd {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ) :
    (productMap U V a).app n trivial ≫
      (Hypercover.snd (U.row t) (V.row t)).app n trivial =
        (Hypercover.snd (U.row s) (V.row s)).app n trivial ≫ (V.map a).app n trivial :=
  (U.snd V).naturality a n

/-- Paths in the rows of a simplicial hypercover. -/
def pathObject : SimplicialHypercover Y where
  row s := (V.row s).pathObject
  map a := (V.map a).pathMap
  map_id s n := by
    exact ((V.map (𝟙 s)).pathMap_congr (V.row s).toEtaleDiagram.id
      (Y.map_id s) (V.map_id s) n).trans ((V.row s).pathMap_id n)
  map_comp a b n := by
    exact ((V.map (a ≫ b)).pathMap_congr ((V.map a).comp (V.map b))
      (Y.map_comp a b) (V.map_comp a b) n).trans ((V.map a).pathMap_comp (V.map b) n)

/-- The pair of endpoints gives a map in both simplicial directions. -/
def pathEndpoints : V.pathObject.Hom (V.product V) (𝟙 Y) where
  app s := (V.row s).pathEndpoints
  naturality {s t} a n := by
    change (V.map a).pathMap.app n trivial ≫ (V.row t).pathEndpoints.app n trivial =
      (V.row s).pathEndpoints.app n trivial ≫ (productMap V V a).app n trivial
    apply Hypercover.product_ext (V.row t) (V.row t)
    · rw [Category.assoc, Category.assoc, product_map_fst, Hypercover.pathEndpoints,
        Hypercover.pathEndpoints, Hypercover.pair_fst, Hypercover.pair_fst_assoc,
        EtaleDiagram.Hom.pathMap_endpoint]
    · rw [Category.assoc, Category.assoc, product_map_snd, Hypercover.pathEndpoints,
        Hypercover.pathEndpoints, Hypercover.pair_snd, Hypercover.pair_snd_assoc,
        EtaleDiagram.Hom.pathMap_endpoint]

/-- Both endpoints together define a special map. -/
theorem isSpecial_pathEndpoints : V.pathEndpoints.IsSpecial :=
  fun s => (V.row s).isSpecial_pathEndpoints

variable {U : SimplicialHypercover X} {V W : SimplicialHypercover Y} {f : X ⟶ Y}

/-- A pair of morphisms gives a morphism to the product over the common base. -/
def pair (φ : U.Hom V f) (ψ : U.Hom W f) : U.Hom (V.product W) f where
  app s := Hypercover.pair (V.row s) (W.row s) (φ.app s) (ψ.app s)
  naturality {s t} a n := by
    change (U.map a).app n trivial ≫
      (Hypercover.pair (V.row t) (W.row t) (φ.app t) (ψ.app t)).app n trivial =
        (Hypercover.pair (V.row s) (W.row s) (φ.app s) (ψ.app s)).app n trivial ≫
          (productMap V W a).app n trivial
    apply Hypercover.product_ext (V.row t) (W.row t)
    · rw [Category.assoc, Category.assoc, product_map_fst, Hypercover.pair_fst,
        Hypercover.pair_fst_assoc, φ.naturality]
    · rw [Category.assoc, Category.assoc, product_map_snd, Hypercover.pair_snd,
        Hypercover.pair_snd_assoc, ψ.naturality]

variable (φ ψ : U.Hom V f)

/-- A hypercover carrying paths between the images of every simplex of the source. -/
def homotopyEqualizer : SimplicialHypercover X :=
  fiberProduct (pair φ ψ) V.pathEndpoints V.isSpecial_pathEndpoints

/-- The projection to the source of the pair of morphisms. -/
def equalizerMap : (homotopyEqualizer φ ψ).Hom U (𝟙 X) :=
  fiberFst (pair φ ψ) V.pathEndpoints V.isSpecial_pathEndpoints

/-- The projection to the path object over the target. -/
def equalizerPath : (homotopyEqualizer φ ψ).Hom V.pathObject f :=
  fiberSnd (pair φ ψ) V.pathEndpoints V.isSpecial_pathEndpoints

/-- The refinement is special, in every row. -/
theorem isSpecial_equalizerMap : (equalizerMap φ ψ).IsSpecial :=
  isSpecial_fiberFst (pair φ ψ) V.pathEndpoints V.isSpecial_pathEndpoints

/-- The row homotopies are compatible in the base direction. -/
def equalizerHomotopy : Homotopy ((equalizerMap φ ψ).comp φ) ((equalizerMap φ ψ).comp ψ) where
  app s := Hypercover.equalizerHomotopy (φ.app s) (ψ.app s)
  naturality {s t} b n a := by
    have e := (equalizerPath φ ψ).naturality_assoc b n ((V.row t).pathEval n a)
    exact e.trans (congrArg (((equalizerPath φ ψ).app s).app n trivial ≫ ·)
      ((V.map b).pathMap_eval n a))

/-- Parallel maps over any common base morphism admit a special homotopy equalizer. -/
theorem exists_special_homotopy_equalizer :
    ∃ (H : SimplicialHypercover X) (h : H.Hom U (𝟙 X)), h.IsSpecial ∧
      Nonempty (Homotopy (h.comp φ) (h.comp ψ)) :=
  ⟨homotopyEqualizer φ ψ, equalizerMap φ ψ, isSpecial_equalizerMap φ ψ, ⟨equalizerHomotopy φ ψ⟩⟩

end SimplicialHypercover

end EtaleHomotopy
