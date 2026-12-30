/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.WidePullback
public import Mathlib.AlgebraicTopology.CechNerve

/-!
# The Čech nerve as an étale hypercover

For an étale map we use the ordinary Čech nerve of schemes. Every positive
degree matching map is an isomorphism: a compatible boundary is determined
by the list of its vertices. Thus an étale surjection gives a hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {U X S : Scheme.{u}} (p : U ⟶ X) [Etale p]

namespace EtaleDiagram

/-- The augmented étale diagram of the Čech nerve of an étale map. -/
def cech : EtaleDiagram X allDegrees where
  obj n _ := (Arrow.mk p).cechNerve _⦋n⦌
  π n _ := WidePullback.base (fun _ : Fin (n + 1) => p)
  etale n _ := Wide.etale_base (fun _ : Fin (n + 1) => p) (fun _ => inferInstance)
  map a _ _ := (Arrow.mk p).cechNerve.map a.op
  map_π _ _ _ := WidePullback.lift_base _ _ _ _
  map_id n _ := (Arrow.mk p).cechNerve.map_id (op ⦋n⦌)
  map_comp a b _ _ _ := (Arrow.mk p).cechNerve.map_comp b.op a.op

namespace Cech

/-- Projection to the vertex indexed by `i`. -/
def proj {n : ℕ} (i : Fin (n + 1)) : (cech p).obj n trivial ⟶ U :=
  WidePullback.π (fun _ : Fin (n + 1) => p) i

@[reassoc (attr := simp)]
theorem proj_p {n : ℕ} (i : Fin (n + 1)) :
    proj p i ≫ p = (cech p).π n trivial := WidePullback.π_arrow _ _

@[reassoc (attr := simp)]
theorem map_proj {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (cech p).map a trivial trivial ≫ proj p i = proj p (n := n) (a.toOrderHom i) :=
  WidePullback.lift_π _ _ _ _ _

/-- Vertices jointly detect equality of maps into a Čech simplex. -/
theorem hom_ext {n : ℕ} {a b : S ⟶ (cech p).obj n trivial}
    (h : ∀ i : Fin (n + 1), a ≫ proj p i = b ≫ proj p i) : a = b := by
  apply WidePullback.hom_ext (fun _ : Fin (n + 1) => p) _ _ h
  have e := congrArg (· ≫ p) (h 0)
  rw [Category.assoc, Category.assoc, proj_p] at e
  exact e

/-- A simplex from the list of its vertices over the same base. -/
def lift {n : ℕ} (s : S ⟶ X) (v : Fin (n + 1) → (S ⟶ U)) (h : ∀ i, v i ≫ p = s) :
    S ⟶ (cech p).obj n trivial := WidePullback.lift s v h

@[reassoc (attr := simp)]
theorem lift_proj {n : ℕ} (s : S ⟶ X) (v : Fin (n + 1) → (S ⟶ U))
    (h : ∀ i, v i ≫ p = s) (i : Fin (n + 1)) :
    lift p s v h ≫ proj p i = v i := WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
theorem lift_π {n : ℕ} (s : S ⟶ X) (v : Fin (n + 1) → (S ⟶ U)) (h : ∀ i, v i ≫ p = s) :
    lift p s v h ≫ (cech p).π n trivial = s := WidePullback.lift_base _ _ _ _

variable {n : ℕ}

/-- Restrict a matching boundary to a lower-dimensional Čech simplex. -/
def face {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (h : m < n) :
    ((cech p).prior n trivial).matching ⟶ (cech p).obj m trivial :=
  ((cech p).prior n trivial).face a h

@[reassoc]
theorem comparison_face {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (h : m < n) :
    (cech p).comparison n trivial ≫ face p a h = (cech p).map a trivial trivial :=
  (cech p).comparison_face trivial a h

/-- A positive dimensional boundary has a unique filling, assembled from its vertices. -/
def fill (hn : 0 < n) : ((cech p).prior n trivial).matching ⟶ (cech p).obj n trivial :=
  lift p ((cech p).prior n trivial).matchingπ
    (fun i => face p (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) hn ≫
      proj p (n := 0) 0)
    (fun i => by
      rw [Category.assoc, proj_p]
      exact ((cech p).prior n trivial).face_π (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) hn)

@[reassoc (attr := simp)]
theorem comparison_fill (hn : 0 < n) :
    (cech p).comparison n trivial ≫ fill p hn = 𝟙 _ := by
  apply hom_ext p
  intro i
  rw [Category.assoc, fill, lift_proj, comparison_face_assoc, map_proj, Category.id_comp]
  rfl

@[reassoc (attr := simp)]
theorem fill_comparison (hn : 0 < n) :
    fill p hn ≫ (cech p).comparison n trivial = 𝟙 _ := by
  apply matching_ext
  · rw [Category.assoc, comparison_π, fill, lift_π, Category.id_comp]
  intro m a hm
  change (fill p hn ≫ (cech p).comparison n trivial) ≫ face p a hm = 𝟙 _ ≫ face p a hm
  rw [Category.assoc, comparison_face, Category.id_comp]
  apply hom_ext p (n := m)
  intro i
  rw [Category.assoc, map_proj, fill, lift_proj]
  have e := ((cech p).prior n trivial).face_map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) a hn hm
  rw [SimplexCategory.const_comp] at e
  change face p a hm ≫ (cech p).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) trivial trivial =
    face p (SimplexCategory.const ⦋0⦌ ⦋n⦌ (a.toOrderHom i)) hn at e
  rw [← e, Category.assoc]
  exact congrArg (_ ≫ ·) (map_proj p (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) 0)

/-- All matching maps after degree zero in a Čech nerve are isomorphisms. -/
theorem isIso_comparison (hn : 0 < n) : IsIso ((cech p).comparison n trivial) :=
  ⟨fill p hn, comparison_fill p hn, fill_comparison p hn⟩

/-- The map in degree zero is surjective for a covering. -/
theorem surjective_comparison_zero [Surjective p] :
    Surjective ((cech p).comparison 0 trivial) := by
  apply surjective_of_geometric_lift
  intro P i x
  obtain ⟨y, hy⟩ := exists_geometric_lift p (x ≫ ((cech p).prior 0 trivial).matchingπ)
  refine ⟨lift p _ (fun _ : Fin (0 + 1) => y) (fun _ => hy), ?_⟩
  apply (cancel_mono ((cech p).prior 0 trivial).matchingπ).mp
  rw [Category.assoc, comparison_π, lift_π]

end Cech

end EtaleDiagram

/-- The Čech nerve of an étale surjection, as a hypercover. -/
def Hypercover.cech [Surjective p] : Hypercover X where
  toEtaleDiagram := EtaleDiagram.cech p
  surjective
    | 0 => EtaleDiagram.Cech.surjective_comparison_zero p
    | n + 1 => by
      have := EtaleDiagram.Cech.isIso_comparison p (Nat.succ_pos n)
      infer_instance

end EtaleHomotopy
