/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Restrictions
public import Nyll.EtaleHomotopy.Fibration.Comparison
public import Nyll.EtaleHomotopy.Fibration.Boundary

/-!
# Comparing frames with equal diagonal cocycles

Vertical edges suffice to descend an equivariant isomorphism of
the vertex torsors. Horizontal edges then force compatibility with
the transition over the edges of the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Labels RightSpace

variable {G : Type u} [Group G] {S T V : Scheme.{u}}

namespace RightSpace

variable {P Q : RightSpace G S} (U : Hypercover S)
  {s : U.simplicial _⦋0⦌ ⟶ P.Y} {t : U.simplicial _⦋0⦌ ⟶ Q.Y}

/-- Comparison on hypercover edges suffices to compare two vertex torsors. -/
theorem existsUnique_iso_of_edges (hs : P.Trivializes (U.π 0 trivial) s)
    (ht : Q.Trivializes (U.π 0 trivial) t) (b : Labels (U.simplicial _⦋1⦌) G)
    (h : P.shift (U.simplicial.δ 0 ≫ s) b = U.simplicial.δ 1 ≫ s)
    (k : Q.shift (U.simplicial.δ 0 ≫ t) b = U.simplicial.δ 1 ≫ t) :
    ∃! φ : P.Iso Q, s ≫ φ.e.hom = t := by
  have := U.surjective_zero
  apply existsUnique_iso_of_sections hs ht
  intro T x y he a ha
  obtain ⟨Z, p, _, _, e, es, et⟩ := U.lift_edge x y he
  have hc : pull p a = pull e b := by
    apply (hs.comp y).free p
    rw [← comp_shift, ha]
    have he' := congrArg (e ≫ ·) h
    erw [comp_shift, ← Category.assoc, et, Category.assoc, ← Category.assoc e, es,
      Category.assoc] at he'
    exact he'.symm
  apply (cancel_epi p).mp
  rw [comp_shift, hc]
  have he' := congrArg (e ≫ ·) k
  erw [comp_shift, ← Category.assoc, et, Category.assoc, ← Category.assoc e, es,
    Category.assoc] at he'
  exact he'

end RightSpace

namespace PrincipalDescent

variable {X : SimplicialObject Scheme.{u}} {D E : PrincipalDescent G X}

theorem rel_map_of_carries (φ : D.toRightSpace.Iso E.toRightSpace)
    {e : T ⟶ X _⦋1⦌} {s t : T ⟶ D.Y} {a : Labels T G}
    (h : D.Carries e s t a) (k : E.Carries e (s ≫ φ.e.hom) (t ≫ φ.e.hom) a)
    {x y : T ⟶ D.Y} (r : D.Rel e x y) :
    E.Rel e (x ≫ φ.e.hom) (y ≫ φ.e.hom) := by
  obtain ⟨b, rfl⟩ := D.principal.transitive s x (h.src.symm.trans r.src)
  have hy := (rel_shift h b).unique_tgt r
  rw [← hy, shift_map _ _ φ.equivariant, shift_map _ _ φ.equivariant,
    shift_map _ _ φ.equivariant]
  exact rel_shift k b

/-- A comparison respecting the transition on a cover respects it globally. -/
def homOfCarries (φ : D.toRightSpace.Iso E.toRightSpace)
    {e : T ⟶ X _⦋1⦌} [Etale e] [Surjective e] {s t : T ⟶ D.Y} {a : Labels T G}
    (h : D.Carries e s t a) (k : E.Carries e (s ≫ φ.e.hom) (t ≫ φ.e.hom) a) :
    Hom D E where
  toIso := φ
  rel {V} {w} {x y} r := by
    let p := pullback.fst w e
    let q := pullback.snd w e
    have hw : p ≫ w = q ≫ e := pullback.condition
    apply FaceTransition.Rel.of_epi p
    rw [hw, ← Category.assoc, ← Category.assoc]
    apply rel_map_of_carries φ (h.comp q)
    · rw [Category.assoc, Category.assoc]
      exact k.comp q
    · rw [← hw]
      exact r.comp p

namespace Frame

variable {U : SimplicialHypercover X} (C : D.Frame U.augmentation) (B : E.Frame U.augmentation)

/-- Equal diagonal cocycles give a unique comparison of the framed vertex torsors. -/
theorem existsUnique_vertex_iso (h : C.word = B.word) :
    ∃! φ : D.toRightSpace.Iso E.toRightSpace, C.s ≫ φ.e.hom = B.s := by
  have k := B.vertical_transition
  rw [← h] at k
  exact existsUnique_iso_of_edges (U.row (op ⦋0⦌)) C.trivializes B.trivializes _
    C.vertical_transition k

/-- Equal diagonal cocycles identify the entire descent data. -/
theorem exists_hom (h : C.word = B.word) :
    ∃ φ : Hom D E, C.s ≫ φ.e.hom = B.s := by
  obtain ⟨φ, hφ, _⟩ := C.existsUnique_vertex_iso B h
  have k := B.horizontal_carries
  erw [← h, ← hφ, ← Category.assoc, ← Category.assoc] at k
  exact ⟨homOfCarries φ C.horizontal_carries k, hφ⟩

end Frame

end PrincipalDescent

end EtaleHomotopy
