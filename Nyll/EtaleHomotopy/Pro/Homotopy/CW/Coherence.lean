/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Rectangle
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Inverse
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Coherent left homotopy inverses

For a levelwise homotopy equivalence of sequences of realized
monomorphisms we choose left homotopy inverses and homotopies by
induction. The maps and their homotopies commute strictly with
the structure maps of the sequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

variable {A B A' B' : SSet.{u}}

/-- A left inverse up to a chosen homotopy. -/
structure Left (f : |A| ⟶ |B|) where
  /-- The left inverse. -/
  g : |B| ⟶ |A|
  /-- The left inverse law. -/
  H : Path (ContinuousMap.id |A|) (g.hom.comp f.hom)

namespace Left

variable {f : |A| ⟶ |B|} {f' : |A'| ⟶ |B'|}

theorem exists_of_equiv (hf : EquivMap f.hom) : Nonempty (Left f) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨TopCat.ofHom e.invFun, path ?_⟩
  rw [← he]
  exact e.left_inv.symm.some

theorem equiv (s : Left f) (hf : EquivMap f.hom) : EquivMap s.g.hom :=
  hf.left_inverse ⟨(homotopy s.H).symm⟩

/-- Two choices of left inverse are compatible if both the inverse and the
homotopy commute with the transition maps. -/
def Compatible (s : Left f) (s' : Left f') (i : A ⟶ A') (j : B ⟶ B') : Prop :=
  SSet.toTop.map j ≫ s'.g = s.g ≫ SSet.toTop.map i ∧
    ∀ t x, s'.H t (SSet.toTop.map i x) = SSet.toTop.map i (s.H t x)

/-- Extend the chosen data across one step of the sequences. -/
theorem step (s : Left f) (i : A ⟶ A') (j : B ⟶ B') [Mono i] [Mono j]
    (hf : EquivMap f.hom) (hf' : EquivMap f'.hom)
    (h : SSet.toTop.map i ≫ f' = f ≫ SSet.toTop.map j) :
    ∃ s' : Left f', s.Compatible s' i j := by
  let p := compRightContinuousMap |A'| (SSet.toTop.map i).hom
  let q := compRightContinuousMap |A'| (SSet.toTop.map j).hom
  let u := compRightContinuousMap |A'| f'.hom
  let v := compRightContinuousMap |A'| f.hom
  have comm (k : C(|B'|, |A'|)) : p (u k) = v (q k) :=
    ContinuousMap.ext fun a ↦ congrArg k (ConcreteCategory.congr_hom h a)
  let H := s.H.map (continuous_postcomp (SSet.toTop.map i).hom)
  obtain ⟨g, hg, K, hK⟩ := rectangle (restriction i |A'|) (restriction j |A'|)
    (hf'.precomp _) (hf.precomp _) comm (ContinuousMap.id |A'|)
    (s.g ≫ SSet.toTop.map i).hom H
  exact ⟨⟨TopCat.ofHom g, K⟩, ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun hg),
    fun t x ↦ DFunLike.congr_fun (hK t) x⟩

end Left

variable {F G : ℕ ⥤ SSet.{u}}

/-- The next transition map of a simplicial diagram. -/
abbrev step (F : ℕ ⥤ SSet.{u}) (n : ℕ) := F.map (homOfLE (Nat.le_succ n))

/-- Chosen left inverses and homotopies throughout a sequence. -/
theorem coherent (a : F ⋙ SSet.toTop ⟶ G ⋙ SSet.toTop)
    (ha : ∀ n, EquivMap (a.app n).hom)
    (hF : ∀ n, Mono (step F n)) (hG : ∀ n, Mono (step G n)) :
    ∃ s : ∀ n, Left (a.app n), ∀ n, (s n).Compatible (s (n + 1)) (step F n) (step G n) := by
  have next (n : ℕ) (s : Left (a.app n)) :
      ∃ s' : Left (a.app (n + 1)), s.Compatible s' (step F n) (step G n) :=
    s.step _ _ (ha n) (ha (n + 1)) (a.naturality (homOfLE (Nat.le_succ n)))
  let s : ∀ n, Left (a.app n) := Nat.rec (Left.exists_of_equiv (ha 0)).some
    (fun n x ↦ (next n x).choose)
  exact ⟨s, fun n ↦ (next n (s n)).choose_spec⟩

end EtaleHomotopy.CW
