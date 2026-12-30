/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameSectionsMap
public import Nyll.EtaleHomotopy.Comparison.ConstantCochains
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cohomology

/-!
# Comparison of cochain complexes with local coefficients

The product description of sections in vertex coordinates identifies the
alternating differential with the twisted simplicial differential.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Comparison

open SimplicialHypercover EtaleFrame

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U V W : SimplicialHypercover X} {D : Type*} [Category* D] [Preadditive D]
  [HasProducts.{u} D] (T : D ⥤ Ab.{u + 1}) [T.Full] [T.Faithful] [T.Additive]
  [PreservesLimitsOfSize.{u, u} T]
  {F G : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}} {A B : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (d : EtaleFrame G U.vertexOpen (T.obj B))
  (φ : V ⟶ U)

omit [LocallyNoetherianLevels X] in
private theorem local_d (L : LocalSystem (components.obj V.diagonal) D) (n : ℕ) :
    L.cochains.d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • L.sectionsMap (SimplexCategory.δ i) := by
  change CochainComplex.of.d (fun k ↦ L.cosimplicial.obj ⦋k⦌)
    (AlternatingCofaceMapComplex.objD L.cosimplicial) n (n + 1) = _
  erw [CochainComplex.of_d]
  rfl

theorem localDegreeIso_comm (n : ℕ) :
    T.map ((refinedSystem T e φ).cochains.d n (n + 1)) ≫ (frameSections T e φ ⦋n + 1⦌).hom =
      (frameSections T e φ ⦋n⦌).hom ≫ ((sectionCochains F).obj (op V)).d n (n + 1) := by
  erw [local_d, sectionCochains_d, T.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [T.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact congrArg ((-1 : ℤ) ^ i.val • ·)
    (frameSections_naturality T e φ (SimplexCategory.δ i))

/-- Local cochains on the simplicial set of components agree with section
cochains of the corresponding sheaf. -/
def localCochainsIso :
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj (refinedSystem T e φ).cochains ≅
      (sectionCochains F).obj (op V) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ frameSections T e φ ⦋n⦌) fun i j h ↦ by
    change i + 1 = j at h
    subst j
    exact (localDegreeIso_comm T e φ i).symm

theorem localCochainsIso_refine (ψ : W ⟶ V) {q : W ⟶ U} (h : ψ ≫ φ = q)
    (k : components.map ψ.down.diagonal ≫ components.map φ.down.diagonal =
      components.map q.down.diagonal) :
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((alternatingCofaceMapComplex D).map
          ((frameSystem U T e).pullAlong (components.map ψ.down.diagonal) k)) ≫
        (localCochainsIso T e q).hom =
      (localCochainsIso T e φ).hom ≫ (sectionCochains F).map ψ.op := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact frameSections_refine T e φ ψ h k ⦋n⦌

theorem localCochainsIso_change (f : F ⟶ G) :
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((alternatingCofaceMapComplex D).map
          (LocalSystem.changeMap ((LocalSystem.pullbackFunctor D
            (components.map φ.down.diagonal)).map (frameSystemMap U T e d f)))) ≫
        (localCochainsIso T d φ).hom =
      (localCochainsIso T e φ).hom ≫ (sectionCochainsMap f).app (op V) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact frameSections_change T e d φ f ⦋n⦌

end EtaleHomotopy.Comparison
