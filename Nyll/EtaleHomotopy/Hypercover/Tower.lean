/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Truncation

/-!
# Gluing successive finite truncations

The schemes in the chosen models need not be definitionally equal at different
stages. The maps are transported from a common stage. Independence of that stage
gives both the simplicial identities and exact recovery of every truncation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X : Scheme.{u}} {I : ℕ → Prop} {n m k l : ℕ}

/-- Equality by comparison of the schemes, projections and operators at each level. -/
theorem ext_of_transport {A B : EtaleDiagram X I}
    (e : ∀ i (hi : I i), A.obj i hi = B.obj i hi)
    (eπ : ∀ i (hi : I i), A.π i hi = eqToHom (e i hi) ≫ B.π i hi)
    (eM : ∀ {i j : ℕ} (a : ⦋i⦌ ⟶ ⦋j⦌) (hi : I i) (hj : I j),
      A.map a hi hj = eqToHom (e j hj) ≫ B.map a hi hj ≫ eqToHom (e i hi).symm) :
    A = B := by
  have ho : A.obj = B.obj := funext fun i => funext (e i)
  cases A
  cases B
  cases ho
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at eπ eM
  congr 1
  · exact funext fun i => funext (eπ i)
  · funext i j a hi hj
    exact eM a hi hj

/-- A compatible tower of all finite truncations. -/
structure Tower (X : Scheme.{u}) where
  /-- The stage with degrees less than `n`. -/
  stage (n : ℕ) : EtaleDiagram X (belowDegree n)
  /-- Compatibility of the chosen models. -/
  restrict : ∀ {m n : ℕ} (h : m ≤ n),
    (stage n).restrict (J := belowDegree m) (fun _ hi => lt_of_lt_of_le hi h) = stage m

namespace Tower

variable (T : Tower X)

/-- Choose the first available stage for the object in each dimension. -/
def obj (n : ℕ) : Scheme.{u} := (T.stage (n + 1)).obj n (Nat.lt_succ_self _)

theorem obj_eq (h : n < k) : T.obj n = (T.stage k).obj n h :=
  congrArg (fun A : EtaleDiagram X (belowDegree (n + 1)) => A.obj n (Nat.lt_succ_self _))
    (T.restrict (show n + 1 ≤ k from h)).symm

/-- Projection in the first available stage. -/
def π (n : ℕ) : T.obj n ⟶ X := (T.stage (n + 1)).π n (Nat.lt_succ_self _)

private theorem π_congr {A B : EtaleDiagram X I} (e : A = B) (i : ℕ) (hi : I i)
    (e' : A.obj i hi = B.obj i hi) :
    A.π i hi = eqToHom e' ≫ B.π i hi := by
  subst B
  exact (Category.id_comp _).symm

theorem π_eq (h : n < k) : T.π n = eqToHom (T.obj_eq h) ≫ (T.stage k).π n h :=
  π_congr (T.restrict (show n + 1 ≤ k from h)).symm n (Nat.lt_succ_self _) (T.obj_eq h)

/-- A transition map calculated in a common stage. -/
def mapAt (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < k) (hn : n < k) : T.obj n ⟶ T.obj m :=
  eqToHom (T.obj_eq hn) ≫ (T.stage k).map a hm hn ≫ eqToHom (T.obj_eq hm).symm

private theorem map_congr {A B : EtaleDiagram X I} (e : A = B)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : I m) (hn : I n) {R S : Scheme.{u}}
    (i : R = A.obj n hn) (j : S = A.obj m hm) (i' : R = B.obj n hn) (j' : S = B.obj m hm) :
    eqToHom i ≫ A.map a hm hn ≫ eqToHom j.symm =
      eqToHom i' ≫ B.map a hm hn ≫ eqToHom j'.symm := by
  subst B
  rfl

theorem mapAt_le (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < k) (hn : n < k) (e : k ≤ l) :
    T.mapAt a hm hn = T.mapAt a (lt_of_lt_of_le hm e) (lt_of_lt_of_le hn e) :=
  map_congr (T.restrict e).symm a hm hn (T.obj_eq hn) (T.obj_eq hm)
    (T.obj_eq (lt_of_lt_of_le hn e)) (T.obj_eq (lt_of_lt_of_le hm e))

/-- A transition map computed in a stage containing both degrees. -/
def map (a : ⦋m⦌ ⟶ ⦋n⦌) : T.obj n ⟶ T.obj m :=
  T.mapAt (k := max m n + 1) a (by omega) (by omega)

theorem map_eq (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < k) (hn : n < k) :
    T.map a = eqToHom (T.obj_eq hn) ≫ (T.stage k).map a hm hn ≫ eqToHom (T.obj_eq hm).symm :=
  T.mapAt_le (k := max m n + 1) (l := k) a (by omega) (by omega) (by omega)

theorem map_π (a : ⦋m⦌ ⟶ ⦋n⦌) : T.map a ≫ T.π m = T.π n := by
  have hm : m < max m n + 1 := by omega
  have hn : n < max m n + 1 := by omega
  rw [T.map_eq a hm hn, T.π_eq hm, T.π_eq hn]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    EtaleDiagram.map_π]

theorem map_id (n : ℕ) : T.map (𝟙 ⦋n⦌) = 𝟙 _ := by
  rw [T.map_eq _ (Nat.lt_succ_self _) (Nat.lt_succ_self _), EtaleDiagram.map_id,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem map_comp (a : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) : T.map (a ≫ b) = T.map b ≫ T.map a := by
  have hl : l < l + m + n + 1 := by omega
  have hm : m < l + m + n + 1 := by omega
  have hn : n < l + m + n + 1 := by omega
  rw [T.map_eq _ hl hn, T.map_eq _ hm hn, T.map_eq _ hl hm, EtaleDiagram.map_comp _ a b hl hm hn]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The full diagram obtained from the tower. -/
def glue : EtaleDiagram X allDegrees where
  obj n _ := T.obj n
  π n _ := T.π n
  etale n _ := (T.stage (n + 1)).etale n (Nat.lt_succ_self _)
  map a _ _ := T.map a
  map_π a _ _ := T.map_π a
  map_id n _ := T.map_id n
  map_comp a b _ _ _ := T.map_comp a b

theorem restrict_glue (n : ℕ) :
    T.glue.restrict (J := belowDegree n) (fun _ _ => trivial) = T.stage n :=
  ext_of_transport (fun _ hi => T.obj_eq hi) (fun _ hi => T.π_eq hi)
    (fun a hi hj => T.map_eq a hi hj)

end Tower

end EtaleDiagram

end EtaleHomotopy
