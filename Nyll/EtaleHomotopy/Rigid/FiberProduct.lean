/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.ProductOver
public import Nyll.EtaleHomotopy.Rigid.Clopen

/-!
# The rigid fiber product as a clopen subscheme

Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 4.2.
Form the ordinary fiber product of the total spaces over the common
base. The pairs of distinguished points choose the components to keep.
Projection to the two factors recovers the geometric point on the base
fiber product, so no component occurs twice.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V W X Y Z : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y} {r : W ⟶ Z}

variable {S : Scheme.{u}} {α : X ⟶ S} {β : Y ⟶ S}
  {f : Z ⟶ X} {g : Z ⟶ Y} {s : U ⟶ S} {t : V ⟶ S}

private theorem paired_components_injective (a : RigidCover P p) (b : RigidCover P q)
    (h : CategoryTheory.IsPullback f g α β)
    (i : W ⟶ U) (j : W ⟶ V)
    (l : ∀ {m : P.ι}, (P.spec m ⟶ Z) → (P.spec m ⟶ W))
    (hi : ∀ {m : P.ι} (z : P.spec m ⟶ Z), l z ≫ i = a.lift (z ≫ f))
    (hj : ∀ {m : P.ι} (z : P.spec m ⟶ Z), l z ≫ j = b.lift (z ≫ g)) :
    Function.Injective (fun x : P.Point Z => ConnectedComponents.mk (l x.2 (P.pt x.1))) := by
  rintro ⟨m, x⟩ ⟨n, y⟩ he
  have hx := a.map_eq_of_component_eq f i l hi (x := ⟨m, x⟩) (y := ⟨n, y⟩) he
  have hy := b.map_eq_of_component_eq g j l hj (x := ⟨m, x⟩) (y := ⟨n, y⟩) he
  have hmn : m = n := congrArg Sigma.fst hx
  subst n
  have hxy := h.hom_ext (k := x) (l := y)
    (eq_of_heq (Sigma.mk.inj hx).2) (eq_of_heq (Sigma.mk.inj hy).2)
  rw [hxy]

/-- The rigid product over any specified pullback of the bases, realized
as an open and closed subscheme of the ordinary product. -/
theorem exists_product_of_isPullback [IsLocallyNoetherian Z]
    (a : RigidCover P p) (b : RigidCover P q)
    (h : CategoryTheory.IsPullback f g α β) (hs : s = p ≫ α) (ht : t = q ≫ β) :
    ∃ (A : Scheme.{u}) (r : A ⟶ Z) (c : RigidCover P r) (j : A ⟶ pullback s t),
      IsOpenImmersion j ∧ IsClosedImmersion j ∧
      c.IsProductOver a b f g (j ≫ pullback.fst s t) (j ≫ pullback.snd s t) := by
  let m := pullback.map s t α β p q (𝟙 S) ((Category.comp_id s).trans hs)
    ((Category.comp_id t).trans ht)
  have : Etale m := MorphismProperty.pullbackMap (P := @Etale) a.etale b.etale hs ht
  have : IsSeparated m :=
    MorphismProperty.pullbackMap (P := @IsSeparated) a.separated b.separated hs ht
  let π := m ≫ h.isoPullback.inv
  have : Etale π := inferInstanceAs (Etale (m ≫ h.isoPullback.inv))
  have : IsSeparated π := inferInstanceAs (IsSeparated (m ≫ h.isoPullback.inv))
  have hπ : π ≫ f = pullback.fst s t ≫ p := by
    rw [show π = m ≫ h.isoPullback.inv from rfl, Category.assoc, h.isoPullback_inv_fst]
    exact pullback.lift_fst _ _ _
  have hπ' : π ≫ g = pullback.snd s t ≫ q := by
    rw [show π = m ≫ h.isoPullback.inv from rfl, Category.assoc, h.isoPullback_inv_snd]
    exact pullback.lift_snd _ _ _
  let l {n : P.ι} (z : P.spec n ⟶ Z) : P.spec n ⟶ pullback s t :=
    pullback.lift (a.lift (z ≫ f)) (b.lift (z ≫ g)) (by
      rw [hs, ht, a.lift_comp_assoc, b.lift_comp_assoc, Category.assoc, Category.assoc, h.w])
  have hl {n : P.ι} (z : P.spec n ⟶ Z) : l z ≫ pullback.fst s t = a.lift (z ≫ f) :=
    pullback.lift_fst _ _ _
  have hl' {n : P.ι} (z : P.spec n ⟶ Z) : l z ≫ pullback.snd s t = b.lift (z ≫ g) :=
    pullback.lift_snd _ _ _
  have hbase {n : P.ι} (z : P.spec n ⟶ Z) : l z ≫ π = z :=
    h.hom_ext (by rw [Category.assoc, hπ, ← Category.assoc, hl, a.lift_comp])
      (by rw [Category.assoc, hπ', ← Category.assoc, hl', b.lift_comp])
  obtain ⟨A, r, c, j, hj⟩ := exists_rigidification (P := P) π l hbase
  have hi := paired_components_injective a b h _ _ l hl hl'
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨A, r, c, j, hj.isOpenImmersion hi, hj.isClosedImmersion hi, ?_, ?_, ?_⟩
  · constructor
    · rw [Category.assoc, ← hπ, ← Category.assoc, hj.comm]
    · intro n z
      rw [← Category.assoc, hj.lift_comp, hl]
  · constructor
    · rw [Category.assoc, ← hπ', ← Category.assoc, hj.comm]
    · intro n z
      rw [← Category.assoc, hj.lift_comp, hl']
  · intro T R _ v e d k k' hk hk'
    let y : T ⟶ pullback s t := pullback.lift k k' (by
      rw [hs, ht, ← Category.assoc, hk.comm, ← Category.assoc k', hk'.comm,
        Category.assoc, Category.assoc, h.w])
    have hy : y ≫ pullback.fst s t = k := pullback.lift_fst _ _ _
    have hy' : y ≫ pullback.snd s t = k' := pullback.lift_snd _ _ _
    have hyπ : y ≫ π = d :=
      h.hom_ext (by rw [Category.assoc, hπ, ← Category.assoc, hy, hk.comm])
        (by rw [Category.assoc, hπ', ← Category.assoc, hy', hk'.comm])
    have hm {n : P.ι} (z : P.spec n ⟶ R) : e.lift z ≫ y = l (e.lift z ≫ d) := by
      apply pullback.hom_ext
      · rw [Category.assoc, hy, hk.lift_comp, hl, Category.assoc]
      · rw [Category.assoc, hy', hk'.lift_comp, hl', Category.assoc]
    obtain ⟨u, ⟨hu, hu'⟩, _⟩ := hj.existsUnique_markedLift e d y hyπ hm
    exact ⟨u, ⟨hu, by rw [← Category.assoc, hu', hy], by rw [← Category.assoc, hu', hy']⟩,
      fun _ h' => h'.1.unique hu⟩

end RigidCover

end EtaleHomotopy
