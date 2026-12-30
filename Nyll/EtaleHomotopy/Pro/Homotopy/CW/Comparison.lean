/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Inverse
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.CopiesColimit
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationSimplex

/-!
# The realization unit on simplices and disjoint unions

Contraction to a vertex proves the assertion for a standard simplex.
An arbitrary coproduct of copies is handled by realizing it as a
product with a discrete space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ContinuousMap
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CW

open Cell

variable {X Y Z : SSet.{u}}

/-- The realization unit is a homotopy equivalence after realization. -/
def Comparison (X : SSet.{u}) : Prop :=
  simplicialWeakEquivalences (sSetTopAdj.unit.app X)

theorem weak_cancel {f : X ⟶ Y} {g : Y ⟶ Z} (hg : simplicialWeakEquivalences g)
    (h : simplicialWeakEquivalences (f ≫ g)) : simplicialWeakEquivalences f := by
  apply EquivMap.cancel_left (k := (SSet.toTop.map g).hom) hg
  change EquivMap (SSet.toTop.map (f ≫ g)).hom at h
  rw [SSet.toTop.map_comp] at h
  exact h

/-- Repeating a simplicial weak equivalence preserves weak equivalence. -/
theorem sum_weakEquivalence (I : Type u) {f : X ⟶ Y} (hf : simplicialWeakEquivalences f) :
    simplicialWeakEquivalences (sumMap I f) := by
  obtain ⟨e, he⟩ := hf
  let a := (TopCat.homeoOfIso (realizedIso I X)).toHomotopyEquiv
  let b := (TopCat.homeoOfIso (realizedIso I Y)).toHomotopyEquiv
  let E := (ContinuousMap.HomotopyEquiv.refl (TopCat.discrete.obj I)).prodCongr e
  have hE : E.toFun = (copiesMap I (SSet.toTop.map f)).hom := by
    change (ContinuousMap.id _).prodMap e.toFun = _
    rw [he]
    rfl
  refine ⟨(a.trans E).trans b.symm, ?_⟩
  change b.invFun.comp (E.toFun.comp a.toFun) = _
  rw [hE]
  change ((realizedIso I X).hom ≫ copiesMap I (SSet.toTop.map f) ≫
    (realizedIso I Y).inv).hom = _
  rw [← Category.assoc, ← realizedIso_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

namespace Comparison

/-- The comparison is invariant under simplicial isomorphisms. -/
theorem of_iso (e : X ≅ Y) (h : Comparison X) : Comparison Y := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  have eq : sSetTopAdj.unit.app Y = e.inv ≫ sSetTopAdj.unit.app X ≫ T.map e.hom := by
    rw [show sSetTopAdj.unit.app X ≫ T.map e.hom = e.hom ≫ sSetTopAdj.unit.app Y from
      (sSetTopAdj.unit.naturality e.hom).symm, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  unfold Comparison
  rw [eq]
  exact simplicialWeakEquivalences.comp_mem _ _ (simplicialWeakEquivalence_of_isIso _)
    (simplicialWeakEquivalences.comp_mem _ _ h (simplicialWeakEquivalence_of_isIso _))

/-- Every standard simplex satisfies the comparison. -/
theorem simplex (n : ℕ) : Comparison (Δ[n] : SSet.{u}) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let p := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let T := SSet.toTop ⋙ TopCat.toSSet
  have h : i ≫ p = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have H : SSet.Homotopy (p ≫ i) (𝟙 _) := standardSimplexContraction n
  have hp : simplicialWeakEquivalences (T.map p) := by
    refine simplicialWeakEquivalence_of_deformation (i := T.map i)
      (by rw [← T.map_comp, h, T.map_id]) ?_
    rw [← T.map_comp, ← T.map_id]
    exact (realizeSimplicialHomotopy H).toSSet
  have := isIso_realizationUnit_point.{u}
  apply weak_cancel (g := T.map p) hp
  rw [← sSetTopAdj.unit.naturality p]
  exact simplicialWeakEquivalences.comp_mem _ _ (simplicialWeakEquivalence_of_deformation h H)
    (simplicialWeakEquivalence_of_isIso _)

/-- The comparison is preserved under disjoint unions of copies. -/
theorem copies (h : Comparison X) (I : Type u) : Comparison (sum I X) := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  let c : Cofan (fun _ : I ↦ T.obj X) := Cofan.mk (sum I (T.obj X)) (sumIn I (T.obj X))
  have hc : IsColimit c := coproductIsCoproduct _
  have hd : IsColimit (Cofan.mk (T.obj (sum I X)) (fun i ↦ T.map (sumIn I X i))) :=
    (isColimitMapCoconeCofanMkEquiv _ _ _).toFun (realizedSingularIsColimit I X)
  let e := hc.coconePointUniqueUpToIso hd
  have he (i : I) : sumIn I (T.obj X) i ≫ e.hom = T.map (sumIn I X i) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hd ⟨i⟩
  have eq : sSetTopAdj.unit.app (sum I X) = sumMap I (sSetTopAdj.unit.app X) ≫ e.hom := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, sumMap, Sigma.ι_map, Category.assoc]
    exact (sSetTopAdj.unit.naturality (sumIn I X i)).trans
      (congrArg (sSetTopAdj.unit.app X ≫ ·) (he i).symm)
  unfold Comparison
  rw [eq]
  exact simplicialWeakEquivalences.comp_mem _ _ (sum_weakEquivalence I h)
    (simplicialWeakEquivalence_of_isIso _)

end Comparison

end EtaleHomotopy.CW
