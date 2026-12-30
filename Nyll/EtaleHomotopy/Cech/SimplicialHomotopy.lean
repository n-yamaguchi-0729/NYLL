/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Homotopy
public import Nyll.EtaleHomotopy.Cech.Simplicial
public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory

/-!
# Maps and homotopies into simplicial Čech nerves

The universal property at the vertices and the unique homotopy of
Friedlander, Proposition 3.1, assemble over a simplicial base. In the
homotopy category there is at most one map into a Čech nerve.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable {X Y B : SimplicialObject Scheme.{u}}
  (p : B ⟶ Y) [∀ s, Etale (p.app s)] [∀ s, Surjective (p.app s)]

/-- A map to a simplicial Čech hypercover amounts to a simplicial map
on the vertices over the given base morphism. -/
def cechHomEquiv (U : SimplicialHypercover X) (f : X ⟶ Y) :
    U.Hom (cech p) f ≃ {v : U.vertices ⟶ B // v ≫ p = U.vertexMap ≫ f} where
  toFun φ := ⟨φ.vertices ≫ cechVertex p, by
    rw [Category.assoc, cechVertex_p, Hom.vertices_vertexMap]⟩
  invFun v := toCech p v.val v.property
  left_inv φ := by
    apply Hom.ext
    funext s
    exact (EtaleDiagram.Cech.homEquiv (p.app s) (U.row s).toEtaleDiagram (f.app s)).symm_apply_apply
      (φ.app s)
  right_inv v := by
    apply Subtype.ext
    apply NatTrans.ext
    funext s
    exact EtaleDiagram.Cech.ofVertices_zero (p.app s) (v.val.app s)
      (NatTrans.congr_app v.property s)

variable {U : SimplicialHypercover X} {f : X ⟶ Y} (φ ψ : U.Hom (cech p) f)

/-- The row homotopies commute with the horizontal simplicial operators. -/
def cechHomotopy : Homotopy φ ψ where
  app s := EtaleDiagram.Cech.homotopy (p.app s) (φ.app s) (ψ.app s)
  naturality {s t} b n a :=
    EtaleDiagram.Cech.homotopy_horizontal (p.app t) (φ.app t) (ψ.app t) (p.app s)
      (φ.app s) (ψ.app s) (U.map b) (B.map b) (Y.map b) (p.naturality b)
      n a (φ.naturality b n) (ψ.naturality b n)

/-- The vertical homotopy of maps to a Čech nerve is unique, also over
an arbitrary simplicial base. -/
theorem cechHomotopy_unique (H : Homotopy φ ψ) : H = cechHomotopy p φ ψ := by
  have e : H.app = (cechHomotopy p φ ψ).app :=
    funext fun s => EtaleDiagram.Cech.homotopy_unique (p.app s) (φ.app s) (ψ.app s) (H.app s)
  suffices ∀ K : Homotopy φ ψ, H.app = K.app → H = K from this _ e
  rintro ⟨k, _⟩ hk
  cases H
  change _ = k at hk
  subst k
  rfl

end SimplicialHypercover

/-- A Čech nerve is subterminal in the homotopy category of hypercovers. -/
theorem HR.subsingleton_hom_cech {X A : Scheme.{u}} (q : A ⟶ X) [Etale q] [Surjective q]
    (U : HR X) : Subsingleton (U ⟶ HR.obj (Hypercover.cech q)) := by
  constructor
  intro a b
  obtain ⟨φ, rfl⟩ := HR.map_surjective U.as (Hypercover.cech q) a
  obtain ⟨ψ, rfl⟩ := HR.map_surjective U.as (Hypercover.cech q) b
  exact HR.map_eq_of_homotopy (EtaleDiagram.Cech.homotopy q φ ψ)

/-- A levelwise Čech nerve is subterminal in the homotopy category of
hypercovers of a simplicial scheme. -/
theorem SimplicialHR.subsingleton_hom_cech {X A : SimplicialObject Scheme.{u}}
    (q : A ⟶ X) [∀ s, Etale (q.app s)] [∀ s, Surjective (q.app s)]
    (U : SimplicialHR X) : Subsingleton (U ⟶ SimplicialHR.obj (SimplicialHypercover.cech q)) := by
  constructor
  intro a b
  obtain ⟨φ, rfl⟩ := SimplicialHR.map_surjective U.as (SimplicialHypercover.cech q) a
  obtain ⟨ψ, rfl⟩ := SimplicialHR.map_surjective U.as (SimplicialHypercover.cech q) b
  exact SimplicialHR.map_eq_of_homotopy (SimplicialHypercover.cechHomotopy q φ ψ)

end EtaleHomotopy
