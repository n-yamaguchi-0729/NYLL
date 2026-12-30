/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Interpolation

/-!
# Exchange of adjacent faces

When two singular simplices agree on the other faces, interpolate
between the chosen faces. The pair of maps has common boundary at
every time. Its difference is therefore transported by the path
of the first vertex in the larger simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory FundamentalGroupoid
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Singular

open Cell

variable {n : ℕ} {Z : TopCat.{u}}

/-- A continuous family going from one face of a singular simplex to the next. -/
def slideMap (u : S Z _⦋n + 1⦌) (i : Fin (n + 1)) :
    (realize ((S Z).δ i.castSucc u)).hom.Homotopy (realize ((S Z).δ i.succ u)).hom where
  toFun w := realize u (slide i w)
  continuous_toFun := (realize u).hom.continuous.comp (slide i).continuous
  map_zero_left x := (congrArg (realize u) ((slide i).apply_zero x)).trans
    (ConcreteCategory.congr_hom (realize_face u i.castSucc) x).symm
  map_one_left x := (congrArg (realize u) ((slide i).apply_one x)).trans
    (ConcreteCategory.congr_hom (realize_face u i.succ) x).symm

/-- Agreement of the remaining faces makes interpolation a homotopy
through pairs with common boundary. -/
theorem slideMap_boundary (u v : S Z _⦋n + 2⦌) (i : Fin (n + 2))
    (ha : Matching ((S Z).δ i.castSucc u) ((S Z).δ i.castSucc v))
    (rest : ∀ j, j ≠ i.castSucc → j ≠ i.succ → (S Z).δ j u = (S Z).δ j v)
    (t : I) (a : shell (n + 1)) :
    slideMap u i (t, inclusion _ a) = slideMap v i (t, inclusion _ a) := by
  change realize u (slide i (t, inclusion _ a)) = realize v (slide i (t, inclusion _ a))
  rcases slide_boundary i t a with h | ⟨k, hka, hkb, y, hy⟩
  · rw [h]
    have e := ha.boundary
    rw [realize_face, realize_face] at e
    exact ConcreteCategory.congr_hom e a
  · rw [← hy]
    have e := congrArg realize (rest k hka hkb)
    rw [realize_face, realize_face] at e
    exact ConcreteCategory.congr_hom e y

variable [Nontrivial (Fin (n + 1))]

/-- Exchange between adjacent faces, measured along any path in the
realized simplex connecting their first vertices. -/
theorem exchange (u v : S Z _⦋n + 2⦌) (i : Fin (n + 2))
    (ha : Matching ((S Z).δ i.castSucc u) ((S Z).δ i.castSucc v))
    (hb : Matching ((S Z).δ i.succ u) ((S Z).δ i.succ v))
    (rest : ∀ j, j ≠ i.castSucc → j ≠ i.succ → (S Z).δ j u = (S Z).δ j v)
    (z z' : Z) (hua : vertex ((S Z).δ i.castSucc u) = z)
    (hva : vertex ((S Z).δ i.castSucc v) = z)
    (hub : vertex ((S Z).δ i.succ u) = z') (hvb : vertex ((S Z).δ i.succ v) = z')
    (p : Path (face i.castSucc (initial (n + 1))) (face i.succ (initial (n + 1))))
    (r : Path z z') (hr : ∀ t, r t = realize u (p t)) :
    (Higher.localSystem (n + 1) Z).map (fromPath (Path.Homotopic.Quotient.mk r))
      (difference _ _ ha z hua hva) = difference _ _ hb z' hub hvb := by
  let H := slideMap u i
  let x := inclusion (n + 1) (mark.{u} n)
  have hs : realize u (face i.castSucc x) = z :=
    (ConcreteCategory.congr_hom (realize_face u i.castSucc) x).symm.trans
      ((realize_mark _).trans hua)
  have ht : realize u (face i.succ x) = z' :=
    (ConcreteCategory.congr_hom (realize_face u i.succ) x).symm.trans
      ((realize_mark _).trans hub)
  let q := (slide.{u} i).evalAt x
  let r' := (q.map (realize u).hom.continuous).cast hs.symm ht.symm
  have he : r.Homotopic r' := by
    have hx : x = initial (n + 1) := inclusion_mark
    let p' : Path (face.{u} i.castSucc x) (face i.succ x) :=
      p.cast (congrArg _ hx) (congrArg _ hx)
    have h : r = (p'.map (realize u).hom.continuous).cast hs.symm ht.symm :=
      Path.ext (funext hr)
    rw [h]
    exact ⟨((Difference.path_homotopic p' q).some.map (realize u).hom).pathCast
      hs.symm ht.symm⟩
  rw [show Path.Homotopic.Quotient.mk r = Path.Homotopic.Quotient.mk r' from Quotient.sound he]
  exact Difference.diff_homotopy (mark n) H (slideMap v i)
    (slideMap_boundary u v i ha rest) r' (fun _ ↦ rfl)

end EtaleHomotopy.Singular
