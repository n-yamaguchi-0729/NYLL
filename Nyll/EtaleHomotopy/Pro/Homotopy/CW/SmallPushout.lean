/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Gluing
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.SmallEquivalence
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Inverse

/-!
# Gluing through a smaller pushout

Replace one of the two pieces by a deformation retract containing
the attaching subspace. The retraction gives a strictly commutative
comparison of realized pushout squares. Its composite with the
inclusion of the small pushout is homotopic to the original map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

variable {A B D P A' B' D' P' Y Z : SSet.{u}}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {t' : A' ⟶ B'} {l' : A' ⟶ D'} {r' : B' ⟶ P'} {b' : D' ⟶ P'}

/-- Gluing when the target pushout is realized after passage to small simplices. -/
theorem small_pushout [Mono t] [Mono t'] (sq : IsPushout t l r b) (sq' : IsPushout t' l' r' b')
    (m : B' ⟶ Y) [Mono m] (k : P' ⟶ Z) (R : Y ⟶ Z) (hR : m ≫ R = r' ≫ k)
    (hm : Compressible (Set.range (SSet.toTop.map m))) (hk : simplicialWeakEquivalences k)
    (a : A ⟶ A') (c : B ⟶ Y) (d : D ⟶ D') (e : P ⟶ Z)
    (ha : simplicialWeakEquivalences a) (hc : simplicialWeakEquivalences c)
    (hd : simplicialWeakEquivalences d)
    (ht : t ≫ c = a ≫ t' ≫ m) (hl : l ≫ d = a ≫ l')
    (hr : r ≫ e = c ≫ R) (hb : b ≫ e = d ≫ b' ≫ k) :
    simplicialWeakEquivalences e := by
  let F := SSet.toTop
  obtain ⟨p, G, hG₀, hG₁, hfix, hp⟩ := strong_retraction m hm
  let p' : F.obj Y ⟶ F.obj B' := TopCat.ofHom p
  let c' := F.map c ≫ p'
  have hmp : F.map m ≫ p' = 𝟙 _ := ConcreteCategory.hom_ext _ _ hp
  have he : EquivMap p := EquivMap.left_inverse (f := (F.map m).hom)
    (weakEquivalence m hm) (by
      change (F.map m ≫ p').hom.Homotopic (TopCat.Hom.hom (𝟙 (F.obj B')))
      rw [hmp])
  have hc' : EquivMap c'.hom := he.comp hc
  have ht' : F.map t ≫ c' = F.map a ≫ F.map t' := by
    unfold c'
    rw [← Category.assoc, ← F.map_comp, ht, F.map_comp, F.map_comp, Category.assoc,
      Category.assoc, hmp, Category.comp_id]
  have hl' : F.map l ≫ F.map d = F.map a ≫ F.map l' := by
    rw [← F.map_comp, hl, F.map_comp]
  have w : F.map t ≫ c' ≫ F.map r' = F.map l ≫ F.map d ≫ F.map b' := by
    rw [← Category.assoc, ht', Category.assoc, ← F.map_comp, sq'.w,
      F.map_comp, ← Category.assoc, ← hl', Category.assoc]
  let e' := (sq.map F).desc _ _ w
  have hr' : F.map r ≫ e' = c' ≫ F.map r' := (sq.map F).inl_desc _ _ w
  have hb' : F.map b ≫ e' = F.map d ≫ F.map b' := (sq.map F).inr_desc _ _ w
  have he' : EquivMap e'.hom := gluing sq sq' ha hc' hd ht' hl' hr' hb'
  have hcomp : EquivMap (e' ≫ F.map k).hom := EquivMap.comp hk he'
  apply hcomp.homotopic
  apply Homotopic.symm
  let H : C(|B|, C(I, |Z|)) :=
    ⟨fun x ↦ (F.map R).hom.comp (G (F.map c x)), by fun_prop⟩
  let K : C(|D|, C(I, |Z|)) := ⟨fun y ↦ ContinuousMap.const I (F.map e (F.map b y)),
    by fun_prop⟩
  refine glue_homotopy (sq.map F) H K (fun x ↦ ?_) (fun x ↦ ?_)
    (fun _ ↦ rfl) (fun y ↦ ?_) (fun x s ↦ ?_)
  · change F.map R (G (F.map c x) 0) = _
    rw [hG₀]
    exact ConcreteCategory.congr_hom (show F.map c ≫ F.map R = F.map r ≫ F.map e by
      rw [← F.map_comp, ← hr, F.map_comp]) x
  · change F.map R (G (F.map c x) 1) = _
    rw [hG₁]
    have h : c' ≫ F.map m ≫ F.map R = F.map r ≫ e' ≫ F.map k := by
      rw [← F.map_comp, hR, F.map_comp, ← Category.assoc, ← hr', Category.assoc]
    exact ConcreteCategory.congr_hom h x
  · have h : F.map b ≫ F.map e = F.map b ≫ e' ≫ F.map k := by
      rw [← F.map_comp, hb, F.map_comp, F.map_comp, ← Category.assoc,
        ← hb', Category.assoc]
    exact ConcreteCategory.congr_hom h y
  · have hx : F.map c (F.map t x) = F.map m (F.map t' (F.map a x)) :=
      ConcreteCategory.congr_hom (show F.map t ≫ F.map c = (F.map a ≫ F.map t') ≫ F.map m by
        rw [← F.map_comp, ht, F.map_comp, F.map_comp, Category.assoc]) x
    change F.map R (G (F.map c (F.map t x)) s) = F.map e (F.map b (F.map l x))
    rw [hx, hfix, ← hx]
    have h : F.map t ≫ F.map c ≫ F.map R = F.map l ≫ F.map b ≫ F.map e := by
      rw [← F.map_comp c, ← hr, F.map_comp, ← Category.assoc, (sq.map F).w, Category.assoc]
    exact ConcreteCategory.congr_hom h x

end EtaleHomotopy.CW
