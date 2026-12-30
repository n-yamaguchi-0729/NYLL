/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePull

/-!
# Changing local coefficients on a pair

A coefficient morphism acts on normalized relative cochains. This
action commutes with restriction along a map of pairs, so vanishing
after restriction can be tested in isomorphic coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X A' X' : SSet.{u}} {L M : LocalSystem X Ab.{u}} (i : A ⟶ X)

/-- Change the local coefficients of a normalized cochain vanishing on a subspace. -/
def relativeChange (φ : L ⟶ M) : L.relativeCochains i ⟶ M.relativeCochains i where
  f n := AddCommGrpCat.ofHom
    ((((normalizedCochainsMap (changeMap φ)).f n).hom.comp
      (L.relativeGroup i n).subtype).codRestrict
      (M.relativeGroup i n) fun v ↦ by
        have h := congrArg (fun k ↦ (normalizedCochainsMap k).f n) (pull_change φ i)
        exact (ConcreteCategory.congr_hom h v.val).trans
          ((congrArg ((normalizedCochainsMap
            (changeMap ((pullbackFunctor _ i).map φ))).f n) v.property).trans (map_zero _)))
  comm' n m _ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext
    (ConcreteCategory.congr_hom ((normalizedCochainsMap (changeMap φ)).comm n m) v.val)

variable {i} {i' : A' ⟶ X'} {a : A' ⟶ A} {b : X' ⟶ X}
  (s : CommSq a i' i b)

@[reassoc]
theorem relativePull_change (φ : L ⟶ M) :
    relativeChange i φ ≫ M.relativePull s =
      L.relativePull s ≫ relativeChange i' ((pullbackFunctor _ b).map φ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext
    (ConcreteCategory.congr_hom (congrArg (fun k ↦ (normalizedCochainsMap k).f n)
      (pull_change φ b)) v.val)

private theorem relativePull_conjugate (e : L ≅ M) :
    relativeChange i e.hom ≫ M.relativePull s ≫
      relativeChange i' ((pullbackFunctor _ b).map e.inv) = L.relativePull s := by
  have hi : relativeChange i e.hom ≫ relativeChange i e.inv = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext m
    have he : changeMap e.hom ≫ changeMap e.inv = 𝟙 L.cosimplicial :=
      ((cosimplicialFunctor X _).mapIso e).hom_inv_id
    exact ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun k ↦ (normalizedCochainsMap k).f m) he) v.val)
  exact (congrArg (fun k ↦ relativeChange i e.hom ≫ k)
    (relativePull_change s e.inv).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.relativePull s) hi).trans
        (Category.id_comp _)))

theorem relativeCohomologyPull_eq_zero_of_iso (e : L ≅ M) {n : ℕ}
    (x : L.relativeCohomology i n)
    (h : M.relativeCohomologyPull s n (homologyMap (relativeChange i e.hom) n x) = 0) :
    L.relativeCohomologyPull s n x = 0 := by
  let F := relativeChange i e.hom
  let G := M.relativePull s
  let φ : (M.pullback b).relativeCochains i' ⟶ (L.pullback b).relativeCochains i' :=
    relativeChange i' ((pullbackFunctor _ b).map e.inv)
  have he : L.relativeCohomologyPull s n =
      homologyMap F n ≫ M.relativeCohomologyPull s n ≫ homologyMap φ n :=
    (congrArg (fun k ↦ homologyMap k n) (relativePull_conjugate s e).symm).trans
      ((homologyMap_comp F (G ≫ φ) n).trans
        (congrArg (homologyMap F n ≫ ·) (homologyMap_comp G φ n)))
  exact (ConcreteCategory.congr_hom he x).trans
    ((congrArg (homologyMap φ n) h).trans (map_zero _))

end EtaleHomotopy.LocalSystem
