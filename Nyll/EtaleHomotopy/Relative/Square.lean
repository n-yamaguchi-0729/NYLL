/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.FiberProduct

/-!
# Special squares of étale diagrams

In Friedlander, *Fibrations in étale homotopy theory*, Definition 1.1,
the source of a morphism of relative hypercovers must map specially to
the pullback of the other three corners. A geometric lifting criterion
makes this condition independent of the chosen pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X Y : Scheme.{u}} {I : ℕ → Prop} [Downward I]
  {A B C : EtaleDiagram X I} {D E F : EtaleDiagram Y I} {f : X ⟶ Y}

/-- The corner map in a commutative square lifts all relative boundaries. -/
structure IsSpecialSquare (a : A.Hom B (𝟙 X)) (b : D.Hom E (𝟙 Y))
    (p : A.Hom D f) (q : B.Hom E f) : Prop where
  /-- The two composites agree. -/
  w : ∀ n hn, a.app n hn ≫ q.app n hn = p.app n hn ≫ b.app n hn
  /-- A boundary lifts with prescribed simplices in the two adjacent corners. -/
  exists_lift : ∀ {P : PointFamily.{u}} {i : P.ι} {n : ℕ} {hn : I n}
    (s : P.spec i ⟶ (A.prior n hn).matching)
    (t : P.spec i ⟶ B.obj n hn) (v : P.spec i ⟶ D.obj n hn),
    s ≫ (a.prior n hn).matchingMap = t ≫ B.comparison n hn →
    s ≫ (p.prior n hn).matchingMap = v ≫ D.comparison n hn →
    t ≫ q.app n hn = v ≫ b.app n hn →
    ∃ r, r ≫ A.comparison n hn = s ∧ r ≫ a.app n hn = t ∧ r ≫ p.app n hn = v

namespace IsSpecialSquare

variable {a : A.Hom B (𝟙 X)} {b : D.Hom E (𝟙 Y)}
  {p : A.Hom D f} {q : B.Hom E f}

/-- The criterion is equivalent to specialness of the induced morphism to the pullback. -/
theorem iff_isSpecial (e : ∀ n hn, a.app n hn ≫ q.app n hn = p.app n hn ≫ b.app n hn) :
    IsSpecialSquare a b p q ↔ (fiberLift q b a p e).IsSpecial := by
  let c := fiberLift q b a p e
  let l := fiberFst q b
  let r := fiberSnd q b
  have left (n) (hn : I n) :
      (c.prior n hn).matchingMap ≫ (l.prior n hn).matchingMap = (a.prior n hn).matchingMap := by
    have eq : ((c.prior n hn).comp (l.prior n hn)).changeBase (Category.id_comp _) =
        a.prior n hn :=
      Hom.ext (funext fun m => funext fun hm => fiberLift_fst _ _ _ _ e m (Downward.lt hm hn))
    rw [← Hom.matchingMap_comp, ← Hom.matchingMap_changeBase _ (Category.id_comp _), eq]
  have right (n) (hn : I n) :
      (c.prior n hn).matchingMap ≫ (r.prior n hn).matchingMap = (p.prior n hn).matchingMap := by
    have eq : ((c.prior n hn).comp (r.prior n hn)).changeBase (Category.id_comp _) =
        p.prior n hn :=
      Hom.ext (funext fun m => funext fun hm => fiberLift_snd _ _ _ _ e m (Downward.lt hm hn))
    rw [← Hom.matchingMap_comp, ← Hom.matchingMap_changeBase _ (Category.id_comp _), eq]
  constructor
  · intro h
    apply Hom.isSpecial_of_lift
    intro P i n hn s z hz
    obtain ⟨t, ht, ha, hp⟩ := h.exists_lift s (z ≫ l.app n hn) (z ≫ r.app n hn)
      (by rw [← left, ← Category.assoc, hz, Category.assoc, ← l.comparison_naturality,
        Category.assoc])
      (by rw [← right, ← Category.assoc, hz, Category.assoc, ← r.comparison_naturality,
        Category.assoc])
      (by rw [Category.assoc, Category.assoc]; exact congrArg (z ≫ ·) (isPullback_fiber q b n hn).w)
    refine ⟨t, ht, fiber_ext q b ?_ ?_⟩
    · rw [Category.assoc, fiberLift_fst, ha]
    · rw [Category.assoc, fiberLift_snd, hp]
  · intro h
    refine ⟨e, ?_⟩
    intro P i n hn s t v ht hv he
    have k := isPullback_fiber q b n hn
    have m := isPullback_matchingMap (l.prior n hn) (r.prior n hn)
      (q.prior n hn) (b.prior n hn) (fun j hj => isPullback_fiber q b j (Downward.lt hj hn))
    obtain ⟨u, hu, hc⟩ := h.exists_lift s (k.lift t v he) (m.hom_ext
      (by rw [Category.assoc, Category.assoc, left, ← l.comparison_naturality,
        IsPullback.lift_fst_assoc, ht])
      (by rw [Category.assoc, Category.assoc, right, ← r.comparison_naturality,
        IsPullback.lift_snd_assoc, hv]))
    refine ⟨u, hu, ?_, ?_⟩
    · rw [← fiberLift_fst q b a p e, ← Category.assoc, hc, IsPullback.lift_fst]
    · rw [← fiberLift_snd q b a p e, ← Category.assoc, hc, IsPullback.lift_snd]

/-- The corresponding square of matching objects commutes. -/
theorem matching_w
    (h : ∀ n hn, a.app n hn ≫ q.app n hn = p.app n hn ≫ b.app n hn)
    (n : ℕ) (hn : I n) :
    (a.prior n hn).matchingMap ≫ (q.prior n hn).matchingMap =
      (p.prior n hn).matchingMap ≫ (b.prior n hn).matchingMap := by
  have e : ((a.prior n hn).comp (q.prior n hn)).changeBase (Category.id_comp _) =
      ((p.prior n hn).comp (b.prior n hn)).changeBase (Category.comp_id _) :=
    Hom.ext (funext fun m => funext fun hm => h m (Downward.lt hm hn))
  rw [← Hom.matchingMap_comp, ← Hom.matchingMap_comp, ← Hom.matchingMap_changeBase _
    (Category.id_comp _), e, Hom.matchingMap_changeBase]

/-- A special square with special bottom side has special top side. -/
theorem top (h : IsSpecialSquare a b p q) (hb : b.IsSpecial) : a.IsSpecial := by
  apply Hom.isSpecial_of_lift
  intro P i n hn s t ht
  obtain ⟨v, hv, he⟩ := hb.exists_lift (s ≫ (p.prior n hn).matchingMap) (t ≫ q.app n hn)
    (by rw [Category.assoc, ← matching_w h.w, ← Category.assoc, ht, Category.assoc,
      Category.assoc, q.comparison_naturality])
  obtain ⟨u, hu, hu', _⟩ := h.exists_lift s t v ht hv.symm he.symm
  exact ⟨u, hu, hu'⟩

/-- A special square with special right side has special left side. -/
theorem left (h : IsSpecialSquare a b p q) (hq : q.IsSpecial) : p.IsSpecial := by
  apply Hom.isSpecial_of_lift
  intro P i n hn s v hv
  obtain ⟨t, ht, he⟩ := hq.exists_lift (s ≫ (a.prior n hn).matchingMap) (v ≫ b.app n hn)
    (by rw [Category.assoc, matching_w h.w, ← Category.assoc, hv, Category.assoc,
      Category.assoc, b.comparison_naturality])
  obtain ⟨u, hu, _, hu'⟩ := h.exists_lift s t v ht.symm hv he
  exact ⟨u, hu, hu'⟩

/-- Every termwise pullback square is special. -/
theorem of_isPullback (h : ∀ n hn, IsPullback (a.app n hn) (p.app n hn)
    (q.app n hn) (b.app n hn)) : IsSpecialSquare a b p q := by
  refine ⟨fun n hn => (h n hn).w, ?_⟩
  intro P i n hn s t v ht hv he
  have k := h n hn
  have m := isPullback_matchingMap (a.prior n hn) (p.prior n hn)
    (q.prior n hn) (b.prior n hn) (fun j hj => h j (Downward.lt hj hn))
  refine ⟨k.lift t v he, m.hom_ext ?_ ?_, k.lift_fst _ _ _, k.lift_snd _ _ _⟩
  · rw [Category.assoc, ← a.comparison_naturality, IsPullback.lift_fst_assoc, ht]
  · rw [Category.assoc, ← p.comparison_naturality, IsPullback.lift_snd_assoc, hv]

/-- Identity squares are special. -/
theorem id (p : A.Hom D f) : IsSpecialSquare A.id D.id p p :=
  of_isPullback fun n hn => by
    change IsPullback (𝟙 _) (p.app n hn) (p.app n hn) (𝟙 _)
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

/-- Special squares compose horizontally. -/
theorem comp {a' : B.Hom C (𝟙 X)} {b' : E.Hom F (𝟙 Y)} {r : C.Hom F f}
    (h : IsSpecialSquare a b p q) (k : IsSpecialSquare a' b' q r) :
    IsSpecialSquare ((a.comp a').changeBase (Category.id_comp _))
      ((b.comp b').changeBase (Category.id_comp _)) p r := by
  constructor
  · intro n hn
    change (a.app n hn ≫ a'.app n hn) ≫ r.app n hn = p.app n hn ≫ b.app n hn ≫ b'.app n hn
    rw [Category.assoc, k.w, ← Category.assoc, h.w, Category.assoc]
  · intro P i n hn s t v ht hv he
    change s ≫ ((a.prior n hn).comp (a'.prior n hn)).matchingMap = _ at ht
    rw [Hom.matchingMap_comp, ← Category.assoc] at ht
    change _ = v ≫ b.app n hn ≫ b'.app n hn at he
    obtain ⟨z, hz, hz', hz''⟩ := k.exists_lift (s ≫ (a.prior n hn).matchingMap) t
      (v ≫ b.app n hn) ht (by rw [Category.assoc, matching_w h.w, ← Category.assoc, hv,
        Category.assoc, Category.assoc, b.comparison_naturality]) (by rw [Category.assoc, he])
    obtain ⟨u, hu, hu', hu''⟩ := h.exists_lift s z v hz.symm hv hz''
    refine ⟨u, hu, ?_, hu''⟩
    change u ≫ a.app n hn ≫ a'.app n hn = t
    rw [← Category.assoc, hu', hz']

end IsSpecialSquare

end EtaleHomotopy.EtaleDiagram
