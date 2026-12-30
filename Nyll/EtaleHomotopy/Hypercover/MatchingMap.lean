/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Matching

/-!
# Functoriality and comparison maps of matching schemes

No change of base is assumed to be étale. The faces alone determine the
functoriality in all positive degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y Z : Scheme.{u}} {n : ℕ} {f : X ⟶ Y} {g : Y ⟶ Z}
  {U : EtaleDiagram X (belowDegree n)} {V : EtaleDiagram Y (belowDegree n)}
  {W : EtaleDiagram Z (belowDegree n)}

/-- Apply a map of lower degrees to the entries of a universal boundary. -/
def Hom.boundary (φ : U.Hom V f) : V.Boundary (U.matchingπ ≫ f) where
  app a hm := U.face a hm ≫ φ.app _ hm
  w a hm := by rw [Category.assoc, φ.w, U.face_π_assoc]
  naturality a b hl hm := by
    rw [Category.assoc, ← φ.naturality, U.face_map_assoc]

/-- The induced morphism of matching schemes. -/
def Hom.matchingMap (φ : U.Hom V f) : U.matching ⟶ V.matching := φ.boundary.lift

@[reassoc (attr := simp)]
theorem Hom.matchingMap_π (φ : U.Hom V f) :
    φ.matchingMap ≫ V.matchingπ = U.matchingπ ≫ f :=
  φ.boundary.lift_π

@[reassoc (attr := simp)]
theorem Hom.matchingMap_face (φ : U.Hom V f) {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    φ.matchingMap ≫ V.face a hm = U.face a hm ≫ φ.app m hm :=
  φ.boundary.lift_face a hm

@[simp]
theorem matchingMap_id (U : EtaleDiagram X (belowDegree n)) :
    U.id.matchingMap = 𝟙 U.matching := by
  refine matching_ext ?_ fun {m} a hm => ?_
  · rw [Hom.matchingMap_π, Category.id_comp, Category.comp_id]
  · rw [Hom.matchingMap_face, Category.id_comp]
    exact Category.comp_id _

@[reassoc]
theorem Hom.matchingMap_comp (φ : U.Hom V f) (ψ : V.Hom W g) :
    (φ.comp ψ).matchingMap = φ.matchingMap ≫ ψ.matchingMap := by
  refine matching_ext ?_ fun {m} a hm => ?_
  · rw [matchingMap_π, Category.assoc, matchingMap_π, matchingMap_π_assoc]
  · rw [matchingMap_face, Category.assoc, matchingMap_face, matchingMap_face_assoc]
    rfl

@[simp]
theorem Hom.matchingMap_changeBase (φ : U.Hom V f) {f' : X ⟶ Y} (e : f = f') :
    (φ.changeBase e).matchingMap = φ.matchingMap := by
  subst f'
  rfl

/-- At degree zero, the empty matching diagram has the base itself as limit. -/
def matchingZeroIso (U : EtaleDiagram X (belowDegree 0)) : U.matching ≅ X where
  hom := U.matchingπ
  inv := Boundary.lift (U := U) (p := 𝟙 X)
    { app := fun {_} _ hm => (Nat.not_lt_zero _ hm).elim
      w := fun {_} _ hm => (Nat.not_lt_zero _ hm).elim
      naturality := fun {_ _} _ _ hl => (Nat.not_lt_zero _ hl).elim }
  hom_inv_id := by
    refine matching_ext ?_ fun _ hm => (Nat.not_lt_zero _ hm).elim
    rw [Category.assoc, Boundary.lift_π, Category.comp_id, Category.id_comp]
  inv_hom_id := Boundary.lift_π _

instance (U : EtaleDiagram X (belowDegree 0)) : IsIso U.matchingπ :=
  U.matchingZeroIso.isIso_hom

end EtaleDiagram

/-- A set of degrees containing every degree lower than any one of its members. -/
class Downward (I : ℕ → Prop) : Prop where
  /-- Closure under passage to smaller degrees. -/
  lt {m n : ℕ} : m < n → I n → I m

instance : Downward allDegrees := ⟨fun _ _ => trivial⟩
instance (k : ℕ) : Downward (belowDegree k) := ⟨fun h h' => Nat.lt_trans h h'⟩

namespace EtaleDiagram

variable {X Y : Scheme.{u}} {I : ℕ → Prop} [Downward I]
  {U : EtaleDiagram X I} {V : EtaleDiagram Y I} {f : X ⟶ Y}

/-- Truncation just below the designated degree. -/
def prior (U : EtaleDiagram X I) (n : ℕ) (hn : I n) : EtaleDiagram X (belowDegree n) :=
  U.restrict (fun _ h => Downward.lt h hn)

/-- Restriction of a morphism to the lower truncations. -/
def Hom.prior (φ : U.Hom V f) (n : ℕ) (hn : I n) : (U.prior n hn).Hom (V.prior n hn) f :=
  φ.restrict (fun _ h => Downward.lt h hn)

/-- The family of all restrictions of an `n`-simplex. -/
def boundary (U : EtaleDiagram X I) (n : ℕ) (hn : I n) :
    (U.prior n hn).Boundary (U.π n hn) where
  app a hm := U.map a (Downward.lt hm hn) hn
  w a hm := U.map_π a (Downward.lt hm hn) hn
  naturality a b hl hm := (U.map_comp a b (Downward.lt hl hn) (Downward.lt hm hn) hn).symm

/-- The canonical comparison with the relative coskeleton in degree `n`. -/
def comparison (U : EtaleDiagram X I) (n : ℕ) (hn : I n) :
    U.obj n hn ⟶ (U.prior n hn).matching := (U.boundary n hn).lift

@[reassoc (attr := simp)]
theorem comparison_π (U : EtaleDiagram X I) (n : ℕ) (hn : I n) :
    U.comparison n hn ≫ (U.prior n hn).matchingπ = U.π n hn :=
  (U.boundary n hn).lift_π

@[reassoc (attr := simp)]
theorem comparison_face (U : EtaleDiagram X I) {m n : ℕ} (hn : I n)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    U.comparison n hn ≫ (U.prior n hn).face a hm = U.map a (Downward.lt hm hn) hn :=
  (U.boundary n hn).lift_face a hm

instance (U : EtaleDiagram X I) (n : ℕ) (hn : I n) : Etale (U.comparison n hn) := by
  have : Etale (U.comparison n hn ≫ (U.prior n hn).matchingπ) := by
    rw [comparison_π]
    infer_instance
  exact Etale.of_comp _ (U.prior n hn).matchingπ

@[reassoc]
theorem Hom.comparison_naturality (φ : U.Hom V f) (n : ℕ) (hn : I n) :
    φ.app n hn ≫ V.comparison n hn = U.comparison n hn ≫ (φ.prior n hn).matchingMap := by
  refine matching_ext ?_ fun {m} a hm => ?_
  · rw [Category.assoc, comparison_π, φ.w, Category.assoc, matchingMap_π, comparison_π_assoc]
  · rw [Category.assoc, comparison_face, Category.assoc, matchingMap_face, comparison_face_assoc]
    exact (φ.naturality a (Downward.lt hm hn) hn).symm

end EtaleDiagram

end EtaleHomotopy
