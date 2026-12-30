/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LevelCohomology
public import Nyll.EtaleHomotopy.Site.LevelCover
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Lifting a section after one surjective étale map

Choose a local lift over a neighborhood of every point. The family has
small index, so its disjoint union is a scheme in the same universe.
The local lifts glue on the disjoint union even for a non-quasi-compact
base. The resulting single étale cover can be used for a refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}} {F G : LevelSheaf X} {U : X.Etale}

/-- Glue arbitrary sections on the disjoint components of an étale object. -/
private theorem exists_section_sigma {I : Type u} (V : I → X.Etale)
    (j : ∀ i, V i ⟶ U) (hj : ∀ i, Mono (j i).left)
    (hd : ∀ {i i' : I} {T : X.Etale} (k : T ⟶ V i) (k' : T ⟶ V i'),
      k ≫ j i = k' ≫ j i' → i ≠ i' → IsEmpty T.left)
    (hc : Sieve.ofArrows V j ∈ X.smallEtaleTopology U)
    (b : ∀ i, F.obj.obj (op (V i))) :
    ∃ s : F.obj.obj (op U), ∀ i, F.obj.map (j i).op s = b i := by
  let P := F.obj ⋙ forget Ab.{u + 1}
  have hCompat : Presieve.Arrows.Compatible P j b := by
    intro i i' T k k' h
    by_cases e : i = i'
    · subst i'
      have hkk' : k = k' := by
        apply MorphismProperty.Over.Hom.ext
        apply (cancel_mono (j i).left).mp
        exact congrArg (fun m : T ⟶ U ↦ m.left) h
      rw [hkk']
    · have : IsEmpty T.left := hd k k' h e
      have ht : ⊥ ∈ X.smallEtaleTopology T :=
        (mem_smallEtaleTopology_iff _).mpr fun t ↦ isEmptyElim t
      have : Subsingleton (F.obj.obj (op T)) :=
        AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfBotCover T ht).isZero
      change F.obj.map k.op (b i) = F.obj.map k'.op (b i')
      exact Subsingleton.elim _ _
  have hs : Presieve.IsSheafFor P (Presieve.ofArrows V j) := by
    apply (Presieve.isSheafFor_iff_generate _).mpr
    exact (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose X.smallEtaleTopology (forget Ab.{u + 1})).obj F).property _ hc
  obtain ⟨s, hs', _⟩ := (Presieve.isSheafFor_arrows_iff P j).mp hs b hCompat
  exact ⟨s, fun i ↦ hs' i⟩

/-- Any section lifts along an epimorphism after one surjective étale map. -/
theorem exists_etale_section_lift (η : F ⟶ G) [Epi η] (a : G.obj.obj (op U)) :
    ∃ (W : X.Etale) (g : W ⟶ U), Surjective g.left ∧
      ∃ s : F.obj.obj (op W), η.hom.app (op W) s = G.obj.map g.op a := by
  have : Sheaf.IsLocallySurjective η :=
    (Sheaf.isLocallySurjective_iff_epi' (J := X.smallEtaleTopology) Ab.{u + 1} η).mpr
      inferInstance
  choose V f hf hcov using
    ((mem_smallEtaleTopology_iff _).mp (Presheaf.imageSieve_mem X.smallEtaleTopology η.hom a))
  let b (i : U.left) := Presheaf.localPreimage η.hom a (f i) (hf i)
  have hb (i : U.left) : η.hom.app (op (V i)) (b i) = G.obj.map (f i).op a :=
    Presheaf.app_localPreimage η.hom a _ _
  let q : (∐ fun i ↦ (V i).left) ⟶ U.left := Sigma.desc fun i ↦ (f i).left
  have : Etale q := IsZariskiLocalAtSource.sigmaDesc
    (P := show MorphismProperty Scheme.{u} from @Etale) (fun i ↦ inferInstance)
  have : Surjective q := Surjective.sigmaDesc_of_union_range_eq_univ
    (Set.eq_univ_of_forall fun i ↦ Set.mem_iUnion.mpr ⟨i, hcov i⟩)
  let W : X.Etale := Scheme.Etale.mk (q ≫ U.hom)
  let g : W ⟶ U := MorphismProperty.Over.homMk q rfl
  let j (i : U.left) : V i ⟶ W :=
    MorphismProperty.Over.homMk (Sigma.ι (fun a ↦ (V a).left) i) (by
      change Sigma.ι (fun a ↦ (V a).left) i ≫ (q ≫ U.hom) = (V i).hom
      rw [← Category.assoc, Sigma.ι_comp_desc]
      exact (f i).w)
  have hjg (i : U.left) : j i ≫ g = f i :=
    MorphismProperty.Over.Hom.ext (Sigma.ι_comp_desc _ i)
  have hc : Sieve.ofArrows V j ∈ X.smallEtaleTopology W := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff j).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, v, hv⟩ := (sigmaOpenCover (fun a ↦ (V a).left)).exists_eq x
    exact Set.mem_iUnion.mpr ⟨i, v, hv⟩
  have hj (i : U.left) : Mono (j i).left :=
    inferInstanceAs (Mono (Sigma.ι (fun a ↦ (V a).left) i))
  have hd {i i' : U.left} {T : X.Etale} (k : T ⟶ V i) (k' : T ⟶ V i')
      (h : k ≫ j i = k' ≫ j i') (e : i ≠ i') : IsEmpty T.left :=
    isEmpty_of_commSq_sigmaι_of_ne (g := fun a ↦ (V a).left) (a := k.left) (b := k'.left)
      ⟨congrArg (fun m : T ⟶ W ↦ m.left) h⟩ e
  obtain ⟨s, hs⟩ := exists_section_sigma (F := F) V j hj hd hc b
  refine ⟨W, g, inferInstanceAs (Surjective q), s, ?_⟩
  apply G.isSeparated W (Sieve.ofArrows V j) hc
  intro T m hm
  obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff V j m).mp hm
  have hi : G.obj.map (j i).op (η.hom.app (op W) s) = G.obj.map (j i).op (G.obj.map g.op a) := by
    rw [← NatTrans.naturality_apply, hs, hb, ← G.obj.map_comp_apply, ← op_comp, hjg]
  rw [op_comp, G.obj.map_comp_apply, G.obj.map_comp_apply, hi]

end EtaleHomotopy
