/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.VertexCover

/-!
# Descending maps from opens above the vertex open

The objects admitting a map to the vertex open form a covering family
on every test object. A compatible rule for maps of sections on these
objects extends uniquely to a morphism of presheaves with sheaf target.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)
  {C : Type*} [Category* C] {F : (EtaleOpen X)ᵒᵖ ⥤ C} {G : Sheaf (etaleTopology X) C}

/-- The vertex open is locally accessible from every object. -/
theorem exists_vertex_lift (V : EtaleOpen X) :
    ∃ (T : (X.obj V.level).Etale) (p : T ⟶ V.obj), Surjective p.left ∧
      Nonempty ((levelInclusion X V.level).obj T ⟶ U.vertexOpen) := by
  obtain ⟨T, p, hp, q, _⟩ := U.exists_diagonal_lift V
  exact ⟨T, p, hp, ⟨q ≫ U.firstVertexMap V.level⟩⟩

/-- A morphism into a sheaf is determined over the vertex open. -/
theorem hom_ext_vertex {f g : F ⟶ G.obj}
    (h : ∀ (V : EtaleOpen X) (_ : V ⟶ U.vertexOpen), f.app (op V) = g.app (op V)) :
    f = g := by
  apply NatTrans.ext
  funext V
  obtain ⟨T, p, hp, ⟨q⟩⟩ := U.exists_vertex_lift V.unop
  apply EtaleOpen.hom_ext_cover G (V := V.unop) p
  erw [← f.naturality, ← g.naturality, h _ q]

variable (m : ∀ (V : EtaleOpen X), (V ⟶ U.vertexOpen) →
    (F.obj (op V) ⟶ G.obj.obj (op V)))
  (hm : ∀ {V W : EtaleOpen X} (g : W ⟶ V) (a : V ⟶ U.vertexOpen) (b : W ⟶ U.vertexOpen),
    F.map g.op ≫ m W b = m V a ≫ G.obj.map g.op)

include hm in
private theorem exists_app (V : EtaleOpen X) :
    ∃ f : F.obj (op V) ⟶ G.obj.obj (op V),
      ∀ (W : EtaleOpen X) (g : W ⟶ V) (a : W ⟶ U.vertexOpen),
        f ≫ G.obj.map g.op = F.map g.op ≫ m W a := by
  let I := Σ W : EtaleOpen X, (W ⟶ V) × (W ⟶ U.vertexOpen)
  let W (i : I) := i.1
  let g (i : I) : W i ⟶ V := i.2.1
  let a (i : I) : W i ⟶ U.vertexOpen := i.2.2
  have hc : Sieve.ofArrows W g ∈ etaleTopology X V := by
    obtain ⟨T, p, hp, ⟨q⟩⟩ := U.exists_vertex_lift V
    let j := (levelInclusion X V.level).map p
    intro v
    refine ⟨T, p, ?_, p.left.surjective v⟩
    exact (Sieve.mem_ofArrows_iff W g j).mpr ⟨⟨_, j, q⟩, 𝟙 _, (Category.id_comp j).symm⟩
  let x (i : I) := F.map (g i).op ≫ m (W i) (a i)
  have hx {Z : EtaleOpen X} {i j : I} (r : Z ⟶ W i) (s : Z ⟶ W j)
      (w : r ≫ g i = s ≫ g j) : x i ≫ G.obj.map r.op = x j ≫ G.obj.map s.op := by
    let p := r ≫ a i
    unfold x
    rw [Category.assoc, Category.assoc, ← hm r (a i) p, ← hm s (a j) p,
      ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, w]
  exact ⟨G.property.amalgamateOfArrows g hc x @hx, fun Z r p ↦
    G.property.amalgamateOfArrows_map g hc x @hx ⟨Z, r, p⟩⟩

include hm in
/-- Glue the rule for maps on all opens equipped with a lift. -/
theorem existsUnique_map :
    ∃! f : F ⟶ G.obj, ∀ (V : EtaleOpen X) (a : V ⟶ U.vertexOpen), f.app (op V) = m V a := by
  choose t ht using exists_app U m hm
  let f : F ⟶ G.obj :=
    { app V := t V.unop
      naturality V W g := by
        obtain ⟨T, p, hp, ⟨q⟩⟩ := U.exists_vertex_lift W.unop
        let j := (levelInclusion X W.unop.level).map p
        apply EtaleOpen.hom_ext_cover G (V := W.unop) p
        change (F.map g ≫ t W.unop) ≫ G.obj.map j.op =
          (t V.unop ≫ G.obj.map g) ≫ G.obj.map j.op
        erw [Category.assoc, Category.assoc, ht _ _ j q, ← G.obj.map_comp]
        change _ = t V.unop ≫ G.obj.map (j ≫ g.unop).op
        erw [ht _ _ (j ≫ g.unop) q, op_comp, F.map_comp, Category.assoc]
        rfl }
  have hf (V : EtaleOpen X) (a : V ⟶ U.vertexOpen) : f.app (op V) = m V a := by
    have h := ht V V (𝟙 V) a
    rw [op_id, F.map_id, G.obj.map_id, Category.id_comp, Category.comp_id] at h
    exact h
  exact ⟨f, hf, fun g hg ↦ U.hom_ext_vertex (fun V a ↦ (hg V a).trans (hf V a).symm)⟩

end EtaleHomotopy.SimplicialHypercover
