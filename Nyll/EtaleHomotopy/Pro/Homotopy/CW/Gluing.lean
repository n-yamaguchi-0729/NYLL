/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Pushout

/-!
# Homotopy gluing for realized simplicial pushouts

A commuting map of two realized pushout squares along monomorphisms
induces a homotopy equivalence of the pushouts if it does so on each
of the three pieces. The comparison maps need only be continuous.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ContinuousMap
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CW

variable {A B D P A' B' D' P' : SSet.{u}}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {t' : A' ⟶ B'} {l' : A' ⟶ D'} {r' : B' ⟶ P'} {b' : D' ⟶ P'}

private theorem commute {X Y X' Y' : TopCat.{u}}
    {p : X ⟶ Y} {q : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (Z : TopCat.{u}) (h : p ≫ g = f ≫ q) (k : C(Y', Z)) :
    pre Z p (pre Z g k) = pre Z f (pre Z q k) :=
  ContinuousMap.ext fun x ↦ congrArg k (ConcreteCategory.congr_hom h x)

/-- Gluing lemma for realized pushouts of simplicial sets. -/
theorem gluing [Mono t] [Mono t'] (sq : IsPushout t l r b) (sq' : IsPushout t' l' r' b')
    {a : |A| ⟶ |A'|} {c : |B| ⟶ |B'|} {d : |D| ⟶ |D'|} {e : |P| ⟶ |P'|}
    (ha : EquivMap a.hom) (hc : EquivMap c.hom) (hd : EquivMap d.hom)
    (ht : SSet.toTop.map t ≫ c = a ≫ SSet.toTop.map t')
    (hl : SSet.toTop.map l ≫ d = a ≫ SSet.toTop.map l')
    (hr : SSet.toTop.map r ≫ e = c ≫ SSet.toTop.map r')
    (hb : SSet.toTop.map b ≫ e = d ≫ SSet.toTop.map b') : EquivMap e.hom := by
  obtain ⟨q, ⟨H⟩⟩ := MappingSquare.surjective (mappingSquare sq |P|) (mappingSquare sq' |P|)
    (ha.precomp _) (hc.precomp _) (hd.precomp _) (commute _ ht) (commute _ hl)
    (commute _ hr) (commute _ hb) (ContinuousMap.id _)
  have hq : (q.comp e.hom).Homotopic (ContinuousMap.id _) := ⟨(homotopy H).symm⟩
  have h : (pre |P'| e (e.hom.comp q)).Homotopic (pre |P'| e (ContinuousMap.id _)) :=
    (Homotopic.refl e.hom).comp hq
  obtain ⟨K⟩ := MappingSquare.injective (mappingSquare sq |P'|) (mappingSquare sq' |P'|)
    (ha.precomp _) (hc.precomp _) (hd.precomp _) (commute _ ht) (commute _ hl)
    (commute _ hr) (commute _ hb) _ _ (path h.some)
  exact ⟨⟨e.hom, q, hq, ⟨homotopy K⟩⟩, rfl⟩

end EtaleHomotopy.CW
