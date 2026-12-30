/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathFiller
public import Nyll.EtaleHomotopy.Relative.Square
public import Nyll.EtaleHomotopy.Hypercover.PathEndpoints

/-!
# The relative path object

Friedlander, *Fibrations in étale homotopy theory*, Lemma 1.3.
For a special map the induced map from its source paths to pairs
of endpoints together with a compatible target path is special.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.Hypercover

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (U : Hypercover X) (V : Hypercover Y)
  (φ : U.Hom V f)

/-- The map on ordered pairs of simplices. -/
def productMap : (U.product U).Hom (V.product V) f :=
  pair V V (((fst U U).comp φ).changeBase (Category.id_comp _))
    (((snd U U).comp φ).changeBase (Category.id_comp _))

/-- The two projections commute with the map on pairs. -/
@[reassoc]
theorem productMap_projection (e : Fin 2) (n : ℕ) :
    (productMap U V φ).app n trivial ≫ (V.endpointProjection e).app n trivial =
      (U.endpointProjection e).app n trivial ≫ φ.app n trivial := by
  fin_cases e
  · exact pair_fst _ _ _ _ _
  · exact pair_snd _ _ _ _ _

/-- Two commuting squares give one commuting square with values in the product. -/
theorem pair_productMap {A : EtaleDiagram X allDegrees} {B : EtaleDiagram Y allDegrees}
    (a b : A.Hom U.toEtaleDiagram (𝟙 X)) (c d : B.Hom V.toEtaleDiagram (𝟙 Y))
    (ψ : A.Hom B f)
    (ha : ∀ n, a.app n trivial ≫ φ.app n trivial = ψ.app n trivial ≫ c.app n trivial)
    (hb : ∀ n, b.app n trivial ≫ φ.app n trivial = ψ.app n trivial ≫ d.app n trivial)
    (n : ℕ) :
    (pair U U a b).app n trivial ≫ (productMap U V φ).app n trivial =
      ψ.app n trivial ≫ (pair V V c d).app n trivial := by
  apply V.product_ext V
  · rw [Category.assoc, Category.assoc, pair_fst, productMap, pair_fst]
    change (pair U U a b).app n trivial ≫ (fst U U).app n trivial ≫ φ.app n trivial = _
    rw [pair_fst_assoc, ha]
  · rw [Category.assoc, Category.assoc, pair_snd, productMap, pair_snd]
    change (pair U U a b).app n trivial ≫ (snd U U).app n trivial ≫ φ.app n trivial = _
    rw [pair_snd_assoc, hb]

/-- Naturality of the pair of endpoints. -/
theorem pathEndpoints_productMap (n : ℕ) :
    U.pathEndpoints.app n trivial ≫ (productMap U V φ).app n trivial =
      φ.pathMap.app n trivial ≫ V.pathEndpoints.app n trivial :=
  pair_productMap U V φ (U.endpoint 0) (U.endpoint 1) (V.endpoint 0) (V.endpoint 1)
    φ.pathMap (fun m => (φ.pathMap_endpoint 0 m).symm) (fun m => (φ.pathMap_endpoint 1 m).symm) n

/-- Lemma 1.3 in its geometric lifting form. -/
theorem isSpecialSquare_pathEndpoints (hφ : φ.IsSpecial) :
    EtaleDiagram.IsSpecialSquare U.pathEndpoints V.pathEndpoints φ.pathMap (productMap U V φ) := by
  refine ⟨fun n _ => pathEndpoints_productMap U V φ n, ?_⟩
  intro P i n hn b y z hy hz he
  let r (e : Fin 2) := y ≫ (U.endpointProjection e).app n trivial
  have hr (e : Fin 2) :
      b ≫ ((U.endpoint e).prior n trivial).matchingMap = r e ≫ U.comparison n trivial := by
    have eq := EtaleDiagram.Hom.matchingMap_triangle
      (U.pathEndpoints.prior n trivial) ((U.endpointProjection e).prior n trivial)
      ((U.endpoint e).prior n trivial) (Category.id_comp _) (fun m _ => U.pathEndpoints_proj e m)
    rw [← eq, ← Category.assoc, hy, Category.assoc,
      ← (U.endpointProjection e).comparison_naturality, ← Category.assoc]
  obtain ⟨t, ht, hr', he'⟩ := hφ.exists_path_filler b r z hr hz (fun e => by
    have eq := congrArg (· ≫ (V.endpointProjection e).app n trivial) he
    rw [Category.assoc, Category.assoc, productMap_projection, V.pathEndpoints_proj,
      ← Category.assoc] at eq
    exact eq)
  refine ⟨t, ht, U.product_ext U ?_ ?_, he'⟩
  · rw [Category.assoc, pathEndpoints, pair_fst]
    exact hr' 0
  · rw [Category.assoc, pathEndpoints, pair_snd]
    exact hr' 1

/-- The induced morphism from paths to the scheme-theoretic fiber product is special. -/
theorem isSpecial_pathCorner (hφ : φ.IsSpecial) :
    (EtaleDiagram.fiberLift (productMap U V φ) V.pathEndpoints U.pathEndpoints φ.pathMap
      (fun n _ => pathEndpoints_productMap U V φ n)).IsSpecial :=
  (EtaleDiagram.IsSpecialSquare.iff_isSpecial _).mp (isSpecialSquare_pathEndpoints U V φ hφ)

end EtaleHomotopy.Hypercover
