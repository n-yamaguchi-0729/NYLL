/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.WidePullback

/-!
# Coextension from a simplicial degree

For an étale scheme Z over X and a dimension p, the simplicial scheme
in Friedlander (1973), Lemma 2.3 has as its n-simplices the power of Z
indexed by all p-simplices of the standard n-simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X Y Z S : Scheme.{u}} (p : ℕ) (q : Z ⟶ X) [Etale q]

/-- The coextension of an étale scheme from dimension p. -/
def degreePower : EtaleDiagram X allDegrees where
  obj n _ := widePullback X (fun _ => Z) (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q)
  π n _ := WidePullback.base (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q)
  etale n _ := Wide.etale_base (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q) (fun _ => inferInstance)
  map {m n} a _ _ := WidePullback.lift (WidePullback.base (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q))
    (fun d : ⦋p⦌ ⟶ ⦋m⦌ => WidePullback.π (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q) (d ≫ a))
    (fun _ => WidePullback.π_arrow _ _)
  map_π _ _ _ := WidePullback.lift_base _ _ _ _
  map_id n _ := by
    apply WidePullback.hom_ext (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q)
    · intro d
      rw [WidePullback.lift_π, Category.comp_id, Category.id_comp]
    · rw [WidePullback.lift_base, Category.id_comp]
  map_comp {l m n} a b _ _ _ := by
    apply WidePullback.hom_ext (fun _ : ⦋p⦌ ⟶ ⦋l⦌ => q)
    · intro d
      rw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π, WidePullback.lift_π,
        Category.assoc]
    · rw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base, WidePullback.lift_base]

namespace DegreePower

variable {p} {m n : ℕ}

/-- Projection onto the factor indexed by a p-simplex. -/
def proj (d : ⦋p⦌ ⟶ ⦋n⦌) : (degreePower p q).obj n trivial ⟶ Z :=
  WidePullback.π (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q) d

@[reassoc]
theorem proj_q (d : ⦋p⦌ ⟶ ⦋n⦌) :
    proj q d ≫ q = (degreePower p q).π n trivial := WidePullback.π_arrow _ _

@[reassoc]
theorem map_proj (a : ⦋m⦌ ⟶ ⦋n⦌) (d : ⦋p⦌ ⟶ ⦋m⦌) :
    (degreePower p q).map a trivial trivial ≫ proj q d = proj q (d ≫ a) :=
  WidePullback.lift_π _ _ _ _ _

/-- Equality is determined by the projections. -/
theorem hom_ext {a b : S ⟶ (degreePower p q).obj n trivial}
    (h : ∀ d : ⦋p⦌ ⟶ ⦋n⦌, a ≫ proj q d = b ≫ proj q d) : a = b := by
  refine WidePullback.hom_ext (fun _ : ⦋p⦌ ⟶ ⦋n⦌ => q) _ _ h ?_
  have e := congrArg (· ≫ q) (h (SimplexCategory.const _ _ 0))
  rw [Category.assoc, Category.assoc, proj_q] at e
  exact e

/-- The simplex determined by a family of sections of the étale scheme. -/
def lift (x : S ⟶ X) (v : (⦋p⦌ ⟶ ⦋n⦌) → (S ⟶ Z)) (h : ∀ d, v d ≫ q = x) :
    S ⟶ (degreePower p q).obj n trivial := WidePullback.lift x v h

@[reassoc]
theorem lift_proj (x : S ⟶ X) (v : (⦋p⦌ ⟶ ⦋n⦌) → (S ⟶ Z)) (h : ∀ d, v d ≫ q = x)
    (d : ⦋p⦌ ⟶ ⦋n⦌) : lift q x v h ≫ proj q d = v d :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc]
theorem lift_π (x : S ⟶ X) (v : (⦋p⦌ ⟶ ⦋n⦌) → (S ⟶ Z)) (h : ∀ d, v d ≫ q = x) :
    lift q x v h ≫ (degreePower p q).π n trivial = x := WidePullback.lift_base _ _ _ _

end DegreePower

end EtaleHomotopy.EtaleDiagram
