/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Space

/-!
# Disjoint sections of a cartesian family

In a specified pullback square, sections of the pullback projection over
the new base correspond to relative points on the original family.
This also identifies the disjointness conditions, with no restriction on
the test schemes used to detect intersections.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory AlgebraicGeometry

universe u v

variable {T S X Y : Scheme.{u}}

/-- Ordered disjoint sections, written as points over the identity of the base. -/
abbrev Marked (p : X ⟶ T) (ι : Type v) := Tuple (Over.mk (𝟙 T)) (Over.mk p) ι

theorem apart_iff_test {A B : Over S} (s t : A ⟶ B) :
    Apart s t ↔ ∀ (W : Scheme.{u}), Nonempty W → ∀ k : W ⟶ A.left,
      k ≫ s.left ≠ k ≫ t.left := by
  constructor
  · intro h W hn k e
    let V := Over.mk (k ≫ A.hom)
    let a : V ⟶ A := Over.homMk k rfl
    apply h V hn a
    ext1
    exact e
  · intro h V hn k e
    exact h V.left hn k.left (congrArg (fun a : V ⟶ B => a.left) e)

variable {i : X ⟶ Y} {p : X ⟶ T} {q : Y ⟶ S} {f : T ⟶ S} (h : IsPullback i p q f)

/-- Forget the first projection of a section of the pullback. -/
def sectionEquiv :
    (Over.mk (𝟙 T) ⟶ Over.mk p) ≃ (Over.mk f ⟶ Over.mk q) where
  toFun s := Over.homMk (s.left ≫ i) (by
    change (s.left ≫ i) ≫ q = f
    have hs : s.left ≫ p = 𝟙 T := Over.w s
    rw [Category.assoc, h.w, ← Category.assoc, hs]
    exact Category.id_comp f)
  invFun t := Over.homMk
    (h.lift t.left (𝟙 T) ((Over.w t).trans (Category.id_comp f).symm)) (h.lift_snd _ _ _)
  left_inv s := by
    ext1
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans (Over.w s).symm
  right_inv t := by
    ext1
    exact h.lift_fst _ _ _

theorem apart_sectionEquiv_iff (s t : Over.mk (𝟙 T) ⟶ Over.mk p) :
    Apart (sectionEquiv h s) (sectionEquiv h t) ↔ Apart s t := by
  rw [apart_iff_test, apart_iff_test]
  constructor
  · intro ha W hn k e
    apply ha W hn k
    change k ≫ s.left ≫ i = k ≫ t.left ≫ i
    rw [← Category.assoc, ← Category.assoc, e]
  · intro ha W hn k e
    apply ha W hn k
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact e
    · have hs : s.left ≫ p = 𝟙 T := Over.w s
      have ht : t.left ≫ p = 𝟙 T := Over.w t
      rw [Category.assoc, Category.assoc, hs, ht]

/-- A family of marked sections in a given cartesian model is a tuple of
relative points on the original scheme, and conversely. -/
def markedEquiv (ι : Type v) : Marked p ι ≃ Tuple (Over.mk f) (Over.mk q) ι where
  toFun s := ⟨fun j => sectionEquiv h (s.val j),
    fun _ _ a => (apart_sectionEquiv_iff h _ _).mpr (s.property a)⟩
  invFun t := ⟨fun j => (sectionEquiv h).symm (t.val j), by
    intro j k a
    rw [← apart_sectionEquiv_iff h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact t.property a⟩
  left_inv s := Subtype.ext (funext fun j => (sectionEquiv h).symm_apply_apply (s.val j))
  right_inv s := Subtype.ext (funext fun j => (sectionEquiv h).apply_symm_apply (s.val j))

variable {ι : Type v}

/-- Pull back the marked sections along the specified cartesian square. -/
def pullMarked (s : Marked q ι) : Marked p ι :=
  (markedEquiv h ι).symm
    (pullTuple (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 S)) s)

theorem pullMarked_comp (s : Marked q ι) (j : ι) :
    ((pullMarked h s).val j).left ≫ i = f ≫ (s.val j).left := by
  have e := (markedEquiv h ι).apply_symm_apply
    (pullTuple (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 S)) s)
  exact congrArg (fun t => (t.val j).left) e

end Nyll.ModuliOfCurves.Configuration
