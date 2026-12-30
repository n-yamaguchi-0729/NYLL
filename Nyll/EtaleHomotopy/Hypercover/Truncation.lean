/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Rigid

/-!
# Truncating rigid diagrams and detecting maps at finite stages

Once uniqueness of maps is available, existence on every truncation suffices
for a map of full diagrams. There is no compatibility assumption on the choices
of finite-stage maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {I : ℕ → Prop} [Downward I]
  {U : RigidDiagram P X allDegrees} {V : RigidDiagram P Y allDegrees}
  {f : X ⟶ Y} {n m : ℕ}

/-- Restrict to the degrees less than `n`. -/
def trunc (U : RigidDiagram P X allDegrees) (n : ℕ) : RigidDiagram P X (belowDegree n) :=
  U.restrict (fun _ _ => trivial)

/-- Truncate one diagram already defined in finitely many degrees. -/
def cut (U : RigidDiagram P X (belowDegree m)) (h : n ≤ m) : RigidDiagram P X (belowDegree n) :=
  U.restrict fun _ hi => lt_of_lt_of_le hi h

/-- Truncation of a map of full diagrams. -/
def Hom.trunc (φ : U.Hom V f) (n : ℕ) : (U.trunc n).Hom (V.trunc n) f :=
  φ.restrict (fun _ _ => trivial)

/-- Restrict a map from a larger to a smaller truncation. -/
def Hom.cut {A : RigidDiagram P X (belowDegree m)} {B : RigidDiagram P Y (belowDegree m)}
    (φ : A.Hom B f) (h : n ≤ m) : (A.cut h).Hom (B.cut h) f :=
  φ.restrict (fun _ hi => lt_of_lt_of_le hi h)

theorem Pointed.trunc (h : U.Pointed) (n : ℕ) : (U.trunc n).Pointed :=
  h.restrict _

theorem Pointed.cut {A : RigidDiagram P X (belowDegree m)}
    (ha : A.Pointed) (h : n ≤ m) : (A.cut h).Pointed :=
  ha.restrict _

/-- Pointedness of a full diagram is detected on finite truncations. -/
theorem pointed_iff_trunc : U.Pointed ↔ ∀ n, (U.trunc n).Pointed := by
  refine ⟨fun hu n => Pointed.trunc hu n, ?_⟩
  intro h m n a _ _ _
  exact h (m + n + 1) a (by unfold belowDegree; omega) (by unfold belowDegree; omega)

/-- The component of a map between two truncations is independent of the truncation. -/
theorem Hom.trunc_app_eq (φ : (U.trunc n).Hom (V.trunc n) f)
    (ψ : (U.trunc m).Hom (V.trunc m) f) (k : ℕ) (hn : k < n) (hm : k < m) :
    φ.app k hn = ψ.app k hm := by
  exact (φ.cut (show k + 1 ≤ n from hn)).app_eq (ψ.cut (show k + 1 ≤ m from hm)) k
    (Nat.lt_succ_self _)

/-- The full map obtained from any choices of maps on the finite truncations. -/
def Hom.glue (φ : ∀ n, (U.trunc n).Hom (V.trunc n) f) : U.Hom V f where
  app k _ := (φ (k + 1)).app k (Nat.lt_succ_self _)
  w k _ := (φ (k + 1)).w k (Nat.lt_succ_self _)
  naturality {i j} a _ _ := by
    have hi : i < i + j + 1 := by omega
    have hj : j < i + j + 1 := by omega
    have e := (φ (i + j + 1)).naturality a hi hj
    rw [trunc_app_eq (φ _) (φ (i + 1)) i hi (Nat.lt_succ_self _),
      trunc_app_eq (φ _) (φ (j + 1)) j hj (Nat.lt_succ_self _)] at e
    exact e
  preserves k _ := (φ (k + 1)).preserves k (Nat.lt_succ_self _)

/-- Existence of a morphism can be checked in finite degrees. -/
theorem nonempty_hom_iff_trunc :
    Nonempty (U.Hom V f) ↔ ∀ n, Nonempty ((U.trunc n).Hom (V.trunc n) f) :=
  ⟨fun ⟨φ⟩ n => ⟨φ.trunc n⟩, fun h => ⟨Hom.glue fun n => Classical.choice (h n)⟩⟩

end RigidDiagram

end EtaleHomotopy
