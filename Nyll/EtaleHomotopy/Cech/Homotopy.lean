/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Maps
public import Nyll.EtaleHomotopy.Hypercover.Homotopy

/-!
# Unique homotopies into a Čech nerve

Friedlander, proof of Proposition 3.1. A vertex of the interval selects one
of the two given morphisms. The individual vertex projections then determine
every copy of the homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram.Cech

variable {X Y B : Scheme.{u}} {U : EtaleDiagram X allDegrees}
    {f : X ⟶ Y} (p : B ⟶ Y) [Etale p] (φ ψ : U.Hom (cech p) f)

/-- Choose the endpoint determined by a vertex of the interval. -/
def endpoint (i : Fin 2) : U.Hom (cech p) f := if i = 0 then φ else ψ

/-- The canonical simplicial homotopy over the base. -/
def homotopy : Homotopy φ ψ where
  app n a := lift p (U.π n trivial ≫ f)
    (fun i => (endpoint p φ ψ (a.toOrderHom i)).app n trivial ≫ proj p i)
    (fun _ => by rw [Category.assoc, proj_p, Hom.w])
  w _ _ := lift_π _ _ _ _
  naturality {m n} b a := by
    apply hom_ext p
    intro i
    rw [Category.assoc, Category.assoc, lift_proj, map_proj, lift_proj,
      Hom.naturality_assoc, map_proj]
    rfl
  zero n := by
    apply hom_ext p
    intro i
    rw [lift_proj]
    rfl
  one n := by
    apply hom_ext p
    intro i
    rw [lift_proj]
    rfl

@[reassoc]
theorem homotopy_proj (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) (i : Fin (n + 1)) :
    (homotopy p φ ψ).app n a ≫ proj p i =
      (endpoint p φ ψ (a.toOrderHom i)).app n trivial ≫ proj p i :=
  lift_proj _ _ _ _ _

/-- Every interval simplex is forced by the endpoints on its vertices. -/
theorem homotopy_app_proj (H : Homotopy φ ψ) (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) (i : Fin (n + 1)) :
    H.app n a ≫ proj p i = (endpoint p φ ψ (a.toOrderHom i)).app n trivial ≫ proj p i := by
  have e := H.naturality_assoc (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) a (proj p (n := 0) 0)
  rw [SimplexCategory.const_comp, map_proj] at e
  refine e.symm.trans ?_
  rw [app_proj p (endpoint p φ ψ (a.toOrderHom i))]
  have z : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases z (a.toOrderHom i) with h | h
  · rw [h, H.zero]
    rfl
  · rw [h, H.one]
    rfl

/-- There is exactly one simplicial homotopy into a Čech nerve between
the prescribed maps. -/
theorem homotopy_unique (H : Homotopy φ ψ) : H = homotopy p φ ψ := by
  have e : H.app = (homotopy p φ ψ).app := by
    funext n a
    apply hom_ext p
    intro i
    rw [homotopy_app_proj, homotopy_proj]
  suffices ∀ K : Homotopy φ ψ, H.app = K.app → H = K from this _ e
  rintro ⟨k, _, _, _, _⟩ hk
  cases H
  change _ = k at hk
  subst k
  rfl

/-- The unique homotopies commute with simultaneous maps of sources and
coverings carrying one pair of endpoints to another. -/
theorem homotopy_horizontal {Z T A : Scheme.{u}} {V : EtaleDiagram Z allDegrees}
    (q : A ⟶ T) [Etale q] {e : Z ⟶ T} (φ' ψ' : V.Hom (cech q) e)
    {t : Z ⟶ X} (α : V.Hom U t) (g : A ⟶ B) (k : T ⟶ Y) (d : g ≫ p = q ≫ k)
    (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌)
    (hφ : α.app n trivial ≫ φ.app n trivial =
      φ'.app n trivial ≫ (map p q g k d).app n trivial)
    (hψ : α.app n trivial ≫ ψ.app n trivial =
      ψ'.app n trivial ≫ (map p q g k d).app n trivial) :
    α.app n trivial ≫ (homotopy p φ ψ).app n a =
      (homotopy q φ' ψ').app n a ≫ (map p q g k d).app n trivial := by
  apply hom_ext p
  intro i
  have h : α.app n trivial ≫ (endpoint p φ ψ (a.toOrderHom i)).app n trivial =
      (endpoint q φ' ψ' (a.toOrderHom i)).app n trivial ≫ (map p q g k d).app n trivial := by
    unfold endpoint
    split
    · exact hφ
    · exact hψ
  rw [Category.assoc, Category.assoc, homotopy_proj, map_app_proj, homotopy_proj_assoc,
    ← Category.assoc, h, Category.assoc, map_app_proj]

end EtaleDiagram.Cech

end EtaleHomotopy
