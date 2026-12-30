/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Transport
public import Nyll.EtaleHomotopy.Fibration.ComponentLabels

/-!
# Cocycles of trivialized principal fibrations

A section over the vertices of a simplicial scheme mapping to the
base gives a cocycle on connected components. We compare these
cocycles under refinement, isomorphism and change of section.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalDescent

open Labels RightSpace

variable {G : Type u} [Group G] {X W V : SimplicialObject Scheme.{u}}

/-- A trivializing section over the vertices of a simplicial scheme over the base. -/
@[ext]
structure Frame (D : PrincipalDescent G X) (q : W ⟶ X) where
  /-- The lift of the vertex map. -/
  s : W _⦋0⦌ ⟶ D.Y
  /-- The lift is over the base. -/
  over : s ≫ D.p = q.app (op ⦋0⦌)

namespace Frame

variable {D E : PrincipalDescent G X} {q : W ⟶ X} (C : Frame D q)

theorem trivializes : D.Trivializes (q.app (op ⦋0⦌)) C.s := D.principal.trivializes _ C.over

theorem endpoint (i : Fin 2) :
    q.app (op ⦋1⦌) ≫ X.δ i = (W.δ i ≫ C.s) ≫ D.p := by
  rw [Category.assoc, C.over, SimplicialObject.δ_naturality]

/-- Group elements describing the transition in this frame. -/
def word : Labels (W _⦋1⦌) G :=
  D.transportLabel (q.app (op ⦋1⦌)) (W.δ 1 ≫ C.s) (W.δ 0 ≫ C.s) (C.endpoint 1) (C.endpoint 0)

theorem carries : D.Carries (q.app (op ⦋1⦌)) (W.δ 1 ≫ C.s) (W.δ 0 ≫ C.s) C.word :=
  carries_transportLabel _ _

private theorem carries_face (i : Fin 3) :
    D.Carries (q.app (op ⦋2⦌) ≫ X.δ i) ((W.δ i ≫ W.δ 1) ≫ C.s)
      ((W.δ i ≫ W.δ 0) ≫ C.s) (pull (W.δ i) C.word) := by
  have h := C.carries.comp (W.δ i)
  rw [SimplicialObject.δ_naturality] at h
  rw [Category.assoc, Category.assoc]
  exact h

private theorem triangle_eq {T : Scheme.{u}} (t : T ⟶ X _⦋2⦌)
    {s₁ s₂ u₁ u₂ v₁ v₂ : T ⟶ D.Y} {a b c : Labels T G}
    (h₁ : D.Carries (t ≫ X.δ 1) s₁ v₁ a) (h₀ : D.Carries (t ≫ X.δ 0) u₁ v₂ b)
    (h₂ : D.Carries (t ≫ X.δ 2) s₂ u₂ c)
    (hs : s₁ = s₂) (hu : u₁ = u₂) (hv : v₁ = v₂) : a = b * c := by
  subst s₂ u₂ v₂
  exact h₁.unique (Carries.triangle t h₂ h₀)

theorem word_cocycle :
    pull (W.δ (1 : Fin 3)) C.word = pull (W.δ 0) C.word * pull (W.δ 2) C.word :=
  triangle_eq (q.app (op ⦋2⦌)) (C.carries_face 1) (C.carries_face 0) (C.carries_face 2)
    (congrArg (· ≫ C.s) (W.δ_comp_δ_self (i := (1 : Fin 2))))
    (congrArg (· ≫ C.s) (W.δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide)).symm)
    (congrArg (· ≫ C.s) (W.δ_comp_δ_self (i := (0 : Fin 2))).symm)

/-- The edge cocycle on the simplicial set of components. -/
def cocycle : EdgeCocycle G (components.obj W) := EdgeCocycle.ofLabels C.word C.word_cocycle

@[simp]
theorem cocycle_apply (x : W _⦋1⦌) : C.cocycle.c (ConnectedComponents.mk x) = C.word x := rfl

theorem labels_cocycle [IsLocallyNoetherian (W _⦋1⦌)] : C.cocycle.labels = C.word := rfl

/-- Change the trivialization by a locally constant element over the vertices. -/
def change (a : Labels (W _⦋0⦌) G) : Frame D q where
  s := D.shift C.s a
  over := (D.shift_over _ _).trans C.over

theorem word_change (a : Labels (W _⦋0⦌) G) :
    (C.change a).word = (pull (W.δ 0) a)⁻¹ * C.word * pull (W.δ 1) a := by
  apply (C.change a).carries.unique
  dsimp only [change]
  rw [comp_shift, comp_shift]
  exact C.carries.change _ _

/-- Transport a frame along an isomorphism of principal descent data. -/
def map (φ : Hom D E) : Frame E q where
  s := C.s ≫ φ.e.hom
  over := by rw [Category.assoc, φ.over, C.over]

theorem word_map (φ : Hom D E) : (C.map φ).word = C.word := by
  apply (C.map φ).carries.unique
  dsimp only [map]
  rw [← Category.assoc, ← Category.assoc]
  exact C.carries.map φ

/-- Restrict a frame to another simplicial scheme over the same base. -/
def refine {r : V ⟶ X} (f : V ⟶ W) (hf : f ≫ q = r) : Frame D r where
  s := f.app (op ⦋0⦌) ≫ C.s
  over := by rw [Category.assoc, C.over, ← NatTrans.comp_app, hf]

theorem word_refine {r : V ⟶ X} (f : V ⟶ W) (hf : f ≫ q = r) :
    (C.refine f hf).word = pull (f.app (op ⦋1⦌)) C.word := by
  apply (C.refine f hf).carries.unique
  have h := C.carries.comp (f.app (op ⦋1⦌))
  rw [← NatTrans.comp_app, hf, ← Category.assoc, ← Category.assoc,
    ← SimplicialObject.δ_naturality, ← SimplicialObject.δ_naturality,
    Category.assoc, Category.assoc] at h
  exact h

theorem cocycle_refine {r : V ⟶ X} (f : V ⟶ W) (hf : f ≫ q = r) :
    (C.refine f hf).cocycle = C.cocycle.pullback (components.map f) := by
  apply EdgeCocycle.ext
  funext x
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  rw [cocycle_apply, word_refine]
  rfl

/-- The gauge equation comparing any two frames related by an isomorphism. -/
theorem gauge_equation (C' : Frame E q) (φ : Hom D E)
    {a : Labels (W _⦋0⦌) G} (ha : E.shift C'.s a = C.s ≫ φ.e.hom) :
    C'.word * pull (W.δ 1) a = pull (W.δ 0) a * C.word := by
  have e : C'.change a = C.map φ := by
    exact Frame.ext ha
  have h := C'.word_change a
  rw [e, C.word_map, mul_assoc, eq_inv_mul_iff_mul_eq] at h
  exact h.symm

end Frame

end EtaleHomotopy.PrincipalDescent
