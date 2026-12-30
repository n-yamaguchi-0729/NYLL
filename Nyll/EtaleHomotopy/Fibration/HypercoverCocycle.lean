/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Boundary
public import Nyll.EtaleHomotopy.Fibration.CoverCocycle

/-!
# Descent of edge cocycles to the Čech nerve

For a hypercover of a scheme the value of a cocycle on an edge
depends only on its two endpoints. Étale descent of locally constant
functions therefore gives a well-defined cocycle on the Čech nerve
of the cover in degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Hypercover

open Labels

variable {G : Type u} [Group G] {S T V : Scheme.{u}} (U : Hypercover S)
  (a : Labels (U.simplicial _⦋1⦌) G)
  (ha : pull (U.simplicial.δ (1 : Fin 3)) a =
    pull (U.simplicial.δ 0) a * pull (U.simplicial.δ 2) a)

theorem face_π (i : Fin 2) :
    U.simplicial.δ i ≫ U.π 0 trivial = U.π 1 trivial := U.map_π _ _ _

include ha in
theorem pull_triangle (A : U.Triangle T) (p : T ⟶ S) (h : ∀ i, A.v i ≫ U.π 0 trivial = p) :
    pull (A.e 1) a = pull (A.e 0) a * pull (A.e 2) a := by
  obtain ⟨Z, f, _, _, t, ht⟩ := A.lift p h
  apply pull_injective f
  rw [pull_mul, ← pull_comp, ← pull_comp, ← pull_comp, ← ht, ← ht, ← ht,
    pull_comp, pull_comp, pull_comp, ha, pull_mul]

include ha in
theorem pull_three {x y z : T ⟶ U.simplicial _⦋0⦌} (e d b : T ⟶ U.simplicial _⦋1⦌)
    (es : e ≫ U.simplicial.δ 1 = x) (et : e ≫ U.simplicial.δ 0 = y)
    (ds : d ≫ U.simplicial.δ 1 = y) (dt : d ≫ U.simplicial.δ 0 = z)
    (bs : b ≫ U.simplicial.δ 1 = x) (bt : b ≫ U.simplicial.δ 0 = z) :
    pull b a = pull d a * pull e a := by
  let A : U.Triangle T :=
    { v := ![x, y, z]
      e := ![d, b, e]
      src := by
        intro i
        fin_cases i
        · exact ds
        · exact bs
        · exact es
      tgt := by
        intro i
        fin_cases i
        · exact dt
        · exact bt
        · exact et }
  have he : x ≫ U.π 0 trivial = e ≫ U.π 1 trivial := by
    erw [← es, Category.assoc, U.face_π]
  have hb : x ≫ U.π 0 trivial = b ≫ U.π 1 trivial := by
    erw [← bs, Category.assoc, U.face_π]
  apply U.pull_triangle a ha A (x ≫ U.π 0 trivial)
  intro i
  fin_cases i
  · rfl
  · change y ≫ _ = _
    erw [← et, Category.assoc, U.face_π, he]
  · change z ≫ _ = _
    erw [← bt, Category.assoc, U.face_π, hb]

include ha in
theorem pull_parallel (e b : T ⟶ U.simplicial _⦋1⦌)
    (hs : e ≫ U.simplicial.δ 1 = b ≫ U.simplicial.δ 1)
    (ht : e ≫ U.simplicial.δ 0 = b ≫ U.simplicial.δ 0) : pull e a = pull b a := by
  let y := e ≫ U.simplicial.δ 0
  let d := y ≫ U.simplicial.σ 0
  have ds : d ≫ U.simplicial.δ 1 = y := by
    rw [show d = y ≫ U.simplicial.σ 0 by rfl, Category.assoc,
      U.simplicial.δ_comp_σ_succ' (show (1 : Fin 2) = (0 : Fin 1).succ by rfl), Category.comp_id]
  have dt : d ≫ U.simplicial.δ 0 = y := by
    rw [show d = y ≫ U.simplicial.σ 0 by rfl, Category.assoc,
      U.simplicial.δ_comp_σ_self' (show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl),
      Category.comp_id]
  exact (U.pull_three a ha e d e rfl rfl ds dt rfl rfl).trans
    (U.pull_three a ha e d b rfl rfl ds dt hs.symm ht.symm).symm

/-- The descended value is prescribed on every edge after every base change. -/
def Represents (x y : T ⟶ U.simplicial _⦋0⦌) (b : Labels T G) : Prop :=
  ∀ {V : Scheme.{u}} (p : V ⟶ T) (e : V ⟶ U.simplicial _⦋1⦌),
    e ≫ U.simplicial.δ 1 = p ≫ x → e ≫ U.simplicial.δ 0 = p ≫ y → pull p b = pull e a

variable {x y z : T ⟶ U.simplicial _⦋0⦌}

include ha in
theorem exists_represents (h : x ≫ U.π 0 trivial = y ≫ U.π 0 trivial) :
    ∃ b : Labels T G, U.Represents a x y b := by
  obtain ⟨Z, f, _, _, e, es, et⟩ := U.lift_edge x y h
  obtain ⟨b, hb⟩ := Labels.exists_of_compatible f (pull e a) (by
    intro R p q hp
    rw [← pull_comp, ← pull_comp]
    apply U.pull_parallel a ha
    · rw [Category.assoc, Category.assoc, es, ← Category.assoc, ← Category.assoc, hp]
    · rw [Category.assoc, Category.assoc, et, ← Category.assoc, ← Category.assoc, hp])
  refine ⟨b, ?_⟩
  intro V p d ds dt
  apply pull_injective (pullback.fst p f)
  rw [← pull_comp, pullback.condition, pull_comp, hb, ← pull_comp, ← pull_comp]
  apply U.pull_parallel a ha
  · rw [Category.assoc, Category.assoc, es, ds, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · rw [Category.assoc, Category.assoc, et, dt, ← Category.assoc, ← Category.assoc,
      pullback.condition]

include ha in
/-- Transition label on a generalized point of the double overlap. -/
def transition (x y : T ⟶ U.simplicial _⦋0⦌)
    (h : x ≫ U.π 0 trivial = y ≫ U.π 0 trivial) : Labels T G :=
  (U.exists_represents a ha h).choose

theorem pull_transition (h : x ≫ U.π 0 trivial = y ≫ U.π 0 trivial)
    (p : V ⟶ T) (e : V ⟶ U.simplicial _⦋1⦌)
    (es : e ≫ U.simplicial.δ 1 = p ≫ x) (et : e ≫ U.simplicial.δ 0 = p ≫ y) :
    pull p (U.transition a ha x y h) = pull e a :=
  (U.exists_represents a ha h).choose_spec p e es et

theorem transition_naturality (p : V ⟶ T) (h : x ≫ U.π 0 trivial = y ≫ U.π 0 trivial)
    (h' : (p ≫ x) ≫ U.π 0 trivial = (p ≫ y) ≫ U.π 0 trivial) :
    pull p (U.transition a ha x y h) = U.transition a ha (p ≫ x) (p ≫ y) h' := by
  obtain ⟨Z, f, _, _, e, es, et⟩ := U.lift_edge _ _ h'
  apply pull_injective f
  rw [← pull_comp, U.pull_transition a ha h' f e es et]
  rw [← Category.assoc] at es et
  exact U.pull_transition a ha h _ _ es et

theorem transition_triangle (h : x ≫ U.π 0 trivial = y ≫ U.π 0 trivial)
    (k : y ≫ U.π 0 trivial = z ≫ U.π 0 trivial) :
    U.transition a ha x z (h.trans k) = U.transition a ha y z k * U.transition a ha x y h := by
  obtain ⟨R, f, _, _, e, es, et⟩ := U.lift_edge x y h
  obtain ⟨A, g, _, _, d, ds, dt⟩ := U.lift_edge (f ≫ y) (f ≫ z)
    (by erw [Category.assoc, k, Category.assoc])
  obtain ⟨B, j, _, _, b, bs, bt⟩ := U.lift_edge (g ≫ f ≫ x) (g ≫ f ≫ z)
    (by erw [Category.assoc, Category.assoc, h, k, Category.assoc, Category.assoc])
  let p := j ≫ g ≫ f
  have he : (j ≫ g ≫ e) ≫ U.simplicial.δ 1 = p ≫ x := by
    simp only [p, Category.assoc, es]
  have ht : (j ≫ g ≫ e) ≫ U.simplicial.δ 0 = p ≫ y := by
    simp only [p, Category.assoc, et]
  have hd : (j ≫ d) ≫ U.simplicial.δ 1 = p ≫ y := by
    simp only [p, Category.assoc, ds]
  have hu : (j ≫ d) ≫ U.simplicial.δ 0 = p ≫ z := by
    simp only [p, Category.assoc, dt]
  have hb : b ≫ U.simplicial.δ 1 = p ≫ x := by simp only [p, Category.assoc, bs]
  have hv : b ≫ U.simplicial.δ 0 = p ≫ z := by simp only [p, Category.assoc, bt]
  apply pull_injective p
  rw [pull_mul, U.pull_transition a ha _ p b hb hv, U.pull_transition a ha k p _ hd hu,
    U.pull_transition a ha h p _ he ht]
  exact U.pull_three a ha _ _ _ he ht hd hu hb hv

/-- A hypercover cocycle descends to the Čech cover in degree zero. -/
def coverCocycle : CoverCocycle G (U.π 0 trivial) where
  c := U.transition a ha
  naturality p _ _ h := U.transition_naturality a ha p h _
  triangle _ _ _ h k := U.transition_triangle a ha h k

/-- Recovery of the given labels on all generalized edges. -/
theorem coverCocycle_edge (e : T ⟶ U.simplicial _⦋1⦌)
    (h : (e ≫ U.simplicial.δ 1) ≫ U.π 0 trivial =
      (e ≫ U.simplicial.δ 0) ≫ U.π 0 trivial) :
    (U.coverCocycle a ha).c (e ≫ U.simplicial.δ 1) (e ≫ U.simplicial.δ 0) h = pull e a :=
  U.pull_transition a ha h (𝟙 T) e (Category.id_comp _).symm (Category.id_comp _).symm

end EtaleHomotopy.Hypercover
