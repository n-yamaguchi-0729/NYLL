/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.DegreePower

/-!
# The universal map to a degree coextension

The coordinate at the identity operator recovers the prescribed morphism
in dimension p. These formulas work over any map of base schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram.DegreePower

variable {X Y A B : Scheme.{u}} {U : EtaleDiagram X allDegrees} {p n : ℕ}
  {f : X ⟶ Y} (q : B ⟶ Y) [Etale q] (v : U.obj p trivial ⟶ B)
  (h : v ≫ q = U.π p trivial ≫ f)

/-- Extend a morphism from a prescribed degree. -/
def ofDegree : U.Hom (degreePower p q) f where
  app n _ := lift q (U.π n trivial ≫ f)
    (fun d : ⦋p⦌ ⟶ ⦋n⦌ => U.map d trivial trivial ≫ v)
    (fun _ => by rw [Category.assoc, h, map_π_assoc])
  w _ _ := lift_π _ _ _ _
  naturality {n m} a _ _ := by
    apply hom_ext q
    intro d
    rw [Category.assoc, Category.assoc, map_proj, lift_proj, lift_proj,
      ← Category.assoc, ← U.map_comp _ _ trivial trivial trivial]

@[reassoc]
theorem ofDegree_proj (d : ⦋p⦌ ⟶ ⦋n⦌) :
    (ofDegree q v h).app n trivial ≫ proj q d = U.map d trivial trivial ≫ v :=
  lift_proj _ _ _ _ _

@[reassoc]
theorem ofDegree_id : (ofDegree q v h).app p trivial ≫ proj q (𝟙 ⦋p⦌) = v := by
  rw [ofDegree_proj, U.map_id, Category.id_comp]

/-- Every map into the coextension is recovered from the identity coordinate. -/
theorem app_proj (φ : U.Hom (degreePower p q) f) (d : ⦋p⦌ ⟶ ⦋n⦌) :
    φ.app n trivial ≫ proj q d =
      U.map d trivial trivial ≫ φ.app p trivial ≫ proj q (𝟙 ⦋p⦌) := by
  rw [φ.naturality_assoc, map_proj, Category.id_comp]

theorem hom_ext_degree {φ ψ : U.Hom (degreePower p q) f}
    (e : φ.app p trivial ≫ proj q (𝟙 ⦋p⦌) = ψ.app p trivial ≫ proj q (𝟙 ⦋p⦌)) :
    φ = ψ := by
  apply Hom.ext
  funext n hn
  apply hom_ext q
  intro d
  rw [app_proj q φ, app_proj q ψ, e]

/-- The universal property, also for diagrams over a change of base. -/
def homEquiv (U : EtaleDiagram X allDegrees) (p : ℕ) (f : X ⟶ Y) :
    U.Hom (degreePower p q) f ≃ {v : U.obj p trivial ⟶ B // v ≫ q = U.π p trivial ≫ f} where
  toFun φ := ⟨φ.app p trivial ≫ proj q (𝟙 ⦋p⦌), by rw [Category.assoc, proj_q, φ.w]⟩
  invFun v := ofDegree q v.val v.property
  left_inv _ := hom_ext_degree q (ofDegree_id _ _ _)
  right_inv _ := Subtype.ext (ofDegree_id _ _ _)

variable (p) (r : A ⟶ X) [Etale r] (g : A ⟶ B) (h : g ≫ q = r ≫ f)

/-- The map of coextensions associated to a commutative square. -/
def map : (degreePower p r).Hom (degreePower p q) f :=
  ofDegree q (proj r (𝟙 ⦋p⦌) ≫ g) (by rw [Category.assoc, h, proj_q_assoc])

@[reassoc]
theorem map_app_proj (d : ⦋p⦌ ⟶ ⦋n⦌) :
    (map p q r g h).app n trivial ≫ proj q d = proj r d ≫ g := by
  rw [map, ofDegree_proj, map_proj_assoc, Category.id_comp]

end EtaleHomotopy.EtaleDiagram.DegreePower
