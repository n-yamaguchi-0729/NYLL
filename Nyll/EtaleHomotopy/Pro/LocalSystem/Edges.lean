/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Transport
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Transport along edges

An edge compares the fibers at its two ends by transport into the
fiber of the edge. The faces of a triangle give the composition law
for these comparisons.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable (L : LocalSystem X A)

/-- Transport is the same around commuting diagrams of simplicial operators. -/
theorem transport_square {i j k l : SimplexCategory}
    (a : i ⟶ j) (b : j ⟶ l) (c : i ⟶ k) (d : k ⟶ l) (he : a ≫ b = c ≫ d)
    {u : X.obj (op i)} {x : X.obj (op j)} {y : X.obj (op k)} {z : X.obj (op l)}
    (ha : X.map a.op x = u) (hb : X.map b.op z = x)
    (hc : X.map c.op y = u) (hd : X.map d.op z = y) :
    L.transport a ha ≫ L.transport b hb = L.transport c hc ≫ L.transport d hd := by
  unfold transport
  erw [← L.obj.map_comp, ← L.obj.map_comp]
  apply congrArg L.obj.map
  apply Quiver.Hom.unop_inj
  apply CategoryTheory.Functor.Elements.hom_ext
  exact congrArg Quiver.Hom.op he

/-- Transport along a simplicial operator as an isomorphism. -/
noncomputable def transportIso {m n : SimplexCategory} (a : m ⟶ n)
    {x : X.obj (op m)} {y : X.obj (op n)} (h : X.map a.op y = x) :
    L.fiber x ≅ L.fiber y :=
  asIso (L.transport a h)

variable {x y z : X _⦋0⦌}

/-- Transport from the first vertex of an edge to its last vertex. -/
noncomputable def along (e : X.Edge x y) : L.fiber x ≅ L.fiber y :=
  L.transportIso (SimplexCategory.δ 1) e.src_eq ≪≫
    (L.transportIso (SimplexCategory.δ 0) e.tgt_eq).symm

/-- Transport to the target and then into the edge is transport into
the edge from the source. -/
@[reassoc]
theorem along_hom_transport (e : X.Edge x y) :
    (L.along e).hom ≫ L.transport (SimplexCategory.δ 0) e.tgt_eq =
      L.transport (SimplexCategory.δ 1) e.src_eq := by
  let p := L.transportIso (SimplexCategory.δ 1) e.src_eq
  let q := L.transportIso (SimplexCategory.δ 0) e.tgt_eq
  change (p.hom ≫ q.inv) ≫ q.hom = p.hom
  rw [Category.assoc, q.inv_hom_id, Category.comp_id]

open SimplexCategory in
/-- A triangle witnesses the composition law for transport. -/
theorem along_comp {e : X.Edge x y} {f : X.Edge y z} {g : X.Edge x z}
    (h : e.CompStruct f g) : (L.along e).hom ≫ (L.along f).hom = (L.along g).hom := by
    have h₂ : L.transport (δ 0) g.tgt_eq ≫ L.transport (δ 1) h.d₁ =
        L.transport (δ 0) f.tgt_eq ≫ L.transport (δ 0) h.d₀ :=
      L.transport_square _ _ _ _ (δ_comp_δ le_rfl) _ _ _ _
    have h₁ : L.transport (δ 1) f.src_eq ≫ L.transport (δ 0) h.d₀ =
        L.transport (δ 0) e.tgt_eq ≫ L.transport (δ 2) h.d₂ :=
      L.transport_square _ _ _ _ (δ_comp_δ (Fin.zero_le 1)).symm _ _ _ _
    have h₀ : L.transport (δ 1) e.src_eq ≫ L.transport (δ 2) h.d₂ =
        L.transport (δ 1) g.src_eq ≫ L.transport (δ 1) h.d₁ :=
      L.transport_square _ _ _ _ (δ_comp_δ le_rfl) _ _ _ _
    have : IsIso (L.transport (δ 0) g.tgt_eq) := (L.transportIso (δ 0) g.tgt_eq).isIso_hom
    have : IsIso (L.transport (δ 1) h.d₁) := (L.transportIso (δ 1) h.d₁).isIso_hom
    apply (cancel_mono (L.transport (δ 0) g.tgt_eq ≫ L.transport (δ 1) h.d₁)).mp
    rw [along_hom_transport_assoc, h₂, Category.assoc, along_hom_transport_assoc,
      h₁, along_hom_transport_assoc, h₀]

end EtaleHomotopy.LocalSystem
