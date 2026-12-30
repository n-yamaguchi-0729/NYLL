/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Noetherian

/-!
# Discrete simplicial covers of a fixed scheme

A map of simplicial sets induces a levelwise étale map between disjoint
unions of copies of the base scheme. If a simplicial scheme maps onto
this cover, its simplicial set of components covers the target labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Copies

variable {B C : Type u} (S : Scheme.{u}) (g : B → C)

theorem etale_relabel : Etale (map (𝟙 S) g) := by
  unfold map desc
  apply IsZariskiLocalAtSource.sigmaDesc (P := show MorphismProperty Scheme.{u} from @Etale)
  intro b
  infer_instance

theorem surjective_relabel (hg : Function.Surjective g) : Surjective (map (𝟙 S) g) := by
  constructor
  intro z
  obtain ⟨⟨c, x⟩, rfl⟩ := (sigmaMk (fun _ : C => S)).surjective z
  obtain ⟨b, rfl⟩ := hg c
  refine ⟨ι S b x, ?_⟩
  rw [sigmaMk_mk]
  change (ι S b ≫ map (𝟙 S) g) x = ι S (g b) x
  rw [ι_map, Category.id_comp]

end Copies

namespace DiscreteCover

variable (S : Scheme.{u}) (K : SSet.{u}) {L : SSet.{u}}

/-- A simplicial scheme with a copy of `S` for each simplex. -/
abbrev space := tensorScheme ((SimplicialObject.const _).obj S) K

theorem noetherian [AlgebraicGeometry.IsNoetherian S] [∀ n, Finite (K.obj n)] :
    NoetherianLevels (space S K) :=
  NoetherianLevels.tensor (X := (SimplicialObject.const _).obj S) (fun _ => inferInstanceAs
    (AlgebraicGeometry.IsNoetherian S)) K

/-- Projection from the components of the copies to their labels. -/
def labels : components.obj (space S K) ⟶ K where
  app n := TypeCat.ofHom fun x => ((Copies.componentEquiv S (K.obj n)).symm x).2
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨⟨x, b⟩, rfl⟩ := (Copies.componentEquiv S (K.obj m)).surjective z
    change ((Copies.componentEquiv S (K.obj n)).symm
      (schemeComponents.map (Copies.map (𝟙 S) (K.map a))
        (Copies.componentEquiv S (K.obj m) (x, b)))).2 =
      K.map a ((Copies.componentEquiv S (K.obj m)).symm
        (Copies.componentEquiv S (K.obj m) (x, b))).2
    rw [Copies.componentEquiv_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {K} (g : K ⟶ L)

/-- The induced étale morphism. -/
abbrev map : space S K ⟶ space S L := tensorSchemeMap (𝟙 _) g

theorem etale (n : SimplexCategoryᵒᵖ) : Etale ((map S g).app n) :=
  Copies.etale_relabel S (g.app n)

theorem surjective (n : SimplexCategoryᵒᵖ) (h : Function.Surjective (g.app n)) :
    Surjective ((map S g).app n) :=
  Copies.surjective_relabel S (g.app n) h

@[reassoc]
theorem map_labels : components.map (map S g) ≫ labels S L = labels S K ≫ g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨⟨x, b⟩, rfl⟩ := (Copies.componentEquiv S (K.obj n)).surjective z
  change ((Copies.componentEquiv S (L.obj n)).symm
    (schemeComponents.map (Copies.map (𝟙 S) (g.app n))
      (Copies.componentEquiv S (K.obj n) (x, b)))).2 =
    g.app n ((Copies.componentEquiv S (K.obj n)).symm
      (Copies.componentEquiv S (K.obj n) (x, b))).2
  rw [Copies.componentEquiv_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {S} {V : SimplicialObject Scheme.{u}}

/-- Surjectivity on the base implies surjectivity on the simplex labels. -/
theorem surjective_labels [Nonempty S] (f : V ⟶ space S K)
    (n : SimplexCategoryᵒᵖ) (h : Surjective (f.app n)) :
    Function.Surjective ((components.map f ≫ labels S K).app n) := by
  intro b
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨v, hv⟩ := h.surj (Copies.ι S b s)
  refine ⟨ConnectedComponents.mk v, ?_⟩
  change ((Copies.componentEquiv S (K.obj n)).symm (ConnectedComponents.mk (f.app n v))).2 = b
  rw [hv]
  exact congrArg Prod.snd
    ((Copies.componentEquiv S (K.obj n)).symm_apply_apply (ConnectedComponents.mk s, b))

end DiscreteCover

end EtaleHomotopy
