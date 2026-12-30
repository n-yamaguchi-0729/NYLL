/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameSystem
public import Nyll.EtaleHomotopy.Components.Hypercover
public import Nyll.EtaleHomotopy.Fibration.Boundary
public import Nyll.EtaleHomotopy.Fibration.DiagonalInclusions

/-!
# Vertex covers in the simplicial étale site

Every test object lifts locally into the diagonal above its own level.
When two maps to the vertex open have the same simplex operator,
they occur locally as the endpoints of a diagonal edge. These are
the two lifting properties used to descend maps in vertex coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {V : EtaleOpen X}

namespace EtaleOpen

/-- A surjective vertical arrow generates a covering sieve. -/
theorem covers_of_surjective {T : (X.obj V.level).Etale} (p : T ⟶ V.obj)
    [Surjective p.left] : Sieve.ofArrows (fun _ : Unit ↦ (levelInclusion X V.level).obj T)
      (fun _ ↦ (levelInclusion X V.level).map p) ∈ etaleTopology X V := by
  intro v
  refine ⟨T, p, ?_, p.left.surjective v⟩
  exact (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨(), 𝟙 _, (Category.id_comp _).symm⟩

/-- Restriction along a surjective vertical arrow is jointly injective. -/
theorem hom_ext_cover {C : Type*} [Category* C] (F : Sheaf (etaleTopology X) C)
    {T : (X.obj V.level).Etale} (p : T ⟶ V.obj) [Surjective p.left]
    {E : C} {a b : E ⟶ F.obj.obj (op V)}
    (h : a ≫ F.obj.map ((levelInclusion X V.level).map p).op =
      b ≫ F.obj.map ((levelInclusion X V.level).map p).op) : a = b :=
  F.property.hom_ext_ofArrows _ (covers_of_surjective (V := V) p) fun _ ↦ h

end EtaleOpen

namespace SimplicialHypercover

variable (U : SimplicialHypercover X)

theorem diagonalOpen_map_base {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    (((diagonalOpens X).obj U).map a).base = a :=
  Category.comp_id a

/-- A test object lifts to the diagonal after a single vertical cover. -/
theorem exists_diagonal_lift (V : EtaleOpen X) :
    ∃ (T : (X.obj V.level).Etale) (p : T ⟶ V.obj), Surjective p.left ∧
      ∃ r : (levelInclusion X V.level).obj T ⟶ U.diagonalOpen V.level, r.base = 𝟙 V.level := by
  let a := U.augmentation.app V.level
  let f := pullback.fst V.hom a
  let T := Scheme.Etale.mk (f ≫ V.hom)
  let p : T ⟶ V.obj := MorphismProperty.Over.homMk f rfl
  refine ⟨T, p, inferInstanceAs (Surjective f), ⟨𝟙 _, pullback.snd V.hom a, ?_⟩, rfl⟩
  change pullback.snd V.hom a ≫ a = (f ≫ V.hom) ≫ X.map (𝟙 _)
  rw [X.map_id, Category.comp_id]
  exact pullback.condition.symm

private theorem verticalIn_face (i : Fin 2) :
    U.verticalIn.app (op ⦋1⦌) ≫ U.diagonal.δ i =
      (U.row (op ⦋0⦌)).simplicial.δ i := by
  erw [← SimplicialObject.δ_naturality, U.verticalIn_zero, Category.comp_id]

/-- Two lifts above the same base vertex are locally endpoints of
a single diagonal edge. -/
theorem exists_vertical_edge (a b : V ⟶ U.vertexOpen) (h : a.base = b.base) :
    ∃ (T : (X.obj V.level).Etale) (p : T ⟶ V.obj), Surjective p.left ∧
      ∃ r : (levelInclusion X V.level).obj T ⟶ U.diagonalOpen (op ⦋1⦌),
        r ≫ ((diagonalOpens X).obj U).δ (1 : Fin 2) = (levelInclusion X V.level).map p ≫ a ∧
        r ≫ ((diagonalOpens X).obj U).δ (0 : Fin 2) = (levelInclusion X V.level).map p ≫ b := by
  let D := U.row (op ⦋0⦌)
  have k : a.left ≫ D.π 0 trivial = b.left ≫ D.π 0 trivial :=
    a.w.trans ((congrArg (fun i ↦ V.hom ≫ X.map i) h).trans b.w.symm)
  obtain ⟨Z, f, hf, hs, l, hl, hl'⟩ := D.lift_edge _ _ k
  let T := Scheme.Etale.mk (f ≫ V.hom)
  let p : T ⟶ V.obj := MorphismProperty.Over.homMk f rfl
  let t := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have m : l ≫ D.π 1 trivial = (f ≫ V.hom) ≫ X.map a.base := by
    erw [← D.map_π (SimplexCategory.δ (1 : Fin 2)) trivial trivial, ← Category.assoc, hl,
      Category.assoc, a.w, Category.assoc]
    rfl
  let r : (levelInclusion X V.level).obj T ⟶ U.diagonalOpen (op ⦋1⦌) :=
    ⟨a.base ≫ t, l ≫ U.verticalIn.app (op ⦋1⦌), by
      change (l ≫ (U.map t).app 1 trivial) ≫ (U.row (op ⦋1⦌)).π 1 trivial =
        (f ≫ V.hom) ≫ X.map (a.base ≫ t)
      erw [Category.assoc l, (U.map t).w, ← Category.assoc l, m, Category.assoc (f ≫ V.hom),
        X.map_comp]
      rfl⟩
  have rb (i : Fin 2) : (r ≫ ((diagonalOpens X).obj U).δ i).base = a.base := by
    change (a.base ≫ t) ≫ (((diagonalOpens X).obj U).map (SimplexCategory.δ i).op).base = _
    erw [diagonalOpen_map_base, Category.assoc,
      Subsingleton.elim (t ≫ (SimplexCategory.δ i).op) (𝟙 _), Category.comp_id]
  have rl (i : Fin 2) : (r ≫ ((diagonalOpens X).obj U).δ i).left =
      l ≫ D.simplicial.δ i :=
    (Category.assoc _ _ _).trans (congrArg (l ≫ ·) (U.verticalIn_face i))
  exact ⟨T, p, hs, r, EtaleOpen.hom_ext ((rb 1).trans (Category.id_comp a.base).symm)
    ((rl 1).trans hl), EtaleOpen.hom_ext ((rb 0).trans (h.trans (Category.id_comp b.base).symm))
      ((rl 0).trans hl')⟩

end SimplicialHypercover

end EtaleHomotopy
