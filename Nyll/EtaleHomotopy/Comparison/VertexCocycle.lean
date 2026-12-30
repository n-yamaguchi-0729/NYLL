/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeCocycle
public import Nyll.EtaleHomotopy.Pro.LocalSystem.FullyFaithful

/-!
# The cocycle of a system in prescribed vertex coordinates

A choice of a common model for the fibers of a local system gives a
cocycle with values in the automorphism group of that model. Isomorphisms
of local systems can be constructed from vertex maps intertwining the
edge transports.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace EtaleHomotopy.LocalSystem

variable {K : SSet.{u}} {A : Type w} [Category.{v} A] {S : A}
  (L : LocalSystem K A) (e : ∀ x : K _⦋0⦌, L.fiber x ≅ S)
  {x y : K _⦋0⦌}

/-- Edge transport expressed in the chosen vertex coordinates. -/
def edgeInFrame (a : K _⦋1⦌) : Aut S :=
  Aut.of ((e _).symm ≪≫ L.along (SSet.Edge.mk' a) ≪≫ e _)

theorem edgeInFrame_eq (a : K.Edge x y) :
    L.edgeInFrame e a.edge = Aut.of ((e x).symm ≪≫ L.along a ≪≫ e y) := by
  generalize h : a.edge = b
  have hx := a.src_eq
  have hy := a.tgt_eq
  rw [h] at hx hy
  subst x y
  rw [show a = SSet.Edge.mk' b from SSet.Edge.ext h]
  rfl

/-- The edge cocycle in the chosen vertex coordinates. -/
def vertexCocycle : EdgeCocycle (Aut S) K where
  c := L.edgeInFrame e
  cocycle t := by
    obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
    rw [h.d₁, h.d₀, h.d₂, edgeInFrame_eq, edgeInFrame_eq, edgeInFrame_eq]
    apply Aut.ext
    apply Iso.ext
    simp only [Aut.mul_asIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← L.along_comp h]

theorem vertexCocycle_along (a : K.Edge x y) :
    (e x).hom ≫ ((L.vertexCocycle e).c a.edge).asIso.hom =
      (L.along a).hom ≫ (e y).hom := by
  unfold vertexCocycle
  dsimp only
  rw [edgeInFrame_eq]
  exact (e x).hom_inv_id_assoc _

variable {L} {M : LocalSystem K A}

/-- An edge-compatible family of isomorphisms gives an isomorphism of systems. -/
def isoOfAlong (f : ∀ x : K _⦋0⦌, L.fiber x ≅ M.fiber x)
    (h : ∀ {x y : K _⦋0⦌} (a : K.Edge x y),
      (L.along a).hom ≫ (f y).hom = (f x).hom ≫ (M.along a).hom) : L ≅ M :=
  (fullyFaithfulMonodromy K A).preimageIso
    (SSet.FundamentalGroupoid.natIsoMk (F := L.monodromy) (G := M.monodromy) f (by
      intro x y a
      erw [monodromy_homMk, monodromy_homMk]
      exact h a))

end EtaleHomotopy.LocalSystem
