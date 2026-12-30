/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Cells
public import Nyll.EtaleHomotopy.Hypercover.Sections
public import Nyll.EtaleHomotopy.Hypercover.Matching
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Schemes of simplicial maps

For a finite nonsingular simplicial set `K`, a map to an augmented simplicial
scheme over `X` is a compatible collection of simplices indexed by `K.N`. We
represent this functor by a finite limit of étale schemes over `X`. This applies
in particular to products of standard simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X S : Scheme.{u}} (U : EtaleDiagram X allDegrees)
  (K : SSet.{u}) [K.Finite] [K.Nonsingular]

/-- The indexing category of nondegenerate simplices, in order of restriction,
has finitely many objects. -/
abbrev cellFintype : Fintype K.Nᵒᵖ :=
  let _ := Fintype.ofFinite K.N
  Fintype.ofEquiv K.N ⟨op, unop, fun _ => rfl, fun _ => rfl⟩

attribute [local instance] cellFintype

/-- The diagram of schemes corresponding to the nondegenerate simplices of `K`. -/
def cellDiagram : K.Nᵒᵖ ⥤ X.Etale where
  obj x := Scheme.Etale.mk (U.π x.unop.dim trivial)
  map {x y} a := MorphismProperty.Over.homMk
    (U.map (SSet.N.monoOfLE (leOfHom a.unop)) trivial trivial) (U.map_π _ _ _)
  map_id x := by
    apply (Scheme.Etale.forget X).map_injective
    apply Over.OverMorphism.ext
    change U.map (SSet.N.monoOfLE (le_refl x.unop)) trivial trivial = 𝟙 _
    rw [SSet.N.monoOfLE_refl, U.map_id]
  map_comp {x y z} a b := by
    apply (Scheme.Etale.forget X).map_injective
    apply Over.OverMorphism.ext
    let h := leOfHom b.unop
    let h' := leOfHom a.unop
    change U.map (SSet.N.monoOfLE (h.trans h')) trivial trivial =
      U.map (SSet.N.monoOfLE h') trivial trivial ≫ U.map (SSet.N.monoOfLE h) trivial trivial
    rw [← SSet.N.monoOfLE_comp, U.map_comp _ _ trivial trivial trivial]

/-- The limit cone over the base. -/
def cellCone : Cone (U.cellDiagram K ⋙ Scheme.Etale.forget X) :=
  (Scheme.Etale.forget X).mapCone (limit.cone (U.cellDiagram K))

/-- The limit represents cones from all test schemes over the base. -/
def cellIsLimit : IsLimit (U.cellCone K) :=
  isLimitOfPreserves (Scheme.Etale.forget X) (limit.isLimit (U.cellDiagram K))

/-- The scheme representing `K`-shaped simplicial maps. -/
def cotensor : Scheme.{u} := (U.cellCone K).pt.left

/-- Structure map of the scheme of simplicial maps. -/
def cotensorπ : U.cotensor K ⟶ X := (U.cellCone K).pt.hom

instance : Etale (U.cotensorπ K) := (limit (U.cellDiagram K)).prop

/-- Projection to a nondegenerate simplex. -/
def cell (x : K.N) : U.cotensor K ⟶ U.obj x.dim trivial :=
  ((U.cellCone K).π.app (op x)).left

@[reassoc (attr := simp)]
theorem cell_π (x : K.N) : U.cell K x ≫ U.π x.dim trivial = U.cotensorπ K :=
  Over.w ((U.cellCone K).π.app (op x))

@[reassoc]
theorem cell_map {x y : K.N} (h : x ≤ y) :
    U.cell K y ≫ U.map (SSet.N.monoOfLE h) trivial trivial = U.cell K x :=
  congrArg Over.Hom.left ((U.cellCone K).w (homOfLE h).op)

/-- The universal simplicial map into the simplicial set of sections. -/
def universal : K ⟶ U.sections (U.cotensorπ K) :=
  Cells.assemble (fun x => ⟨U.cell K x, U.cell_π K x⟩)
    (fun {_ _} h => Subtype.ext (U.cell_map K h))

/-- Evaluation on any simplex, including degenerate ones. -/
def eval {n : ℕ} (x : K _⦋n⦌) : U.cotensor K ⟶ U.obj n trivial :=
  ((U.universal K).app (op ⦋n⦌) x).val

@[reassoc (attr := simp)]
theorem eval_π {n : ℕ} (x : K _⦋n⦌) : U.eval K x ≫ U.π n trivial = U.cotensorπ K :=
  ((U.universal K).app (op ⦋n⦌) x).property

@[reassoc]
theorem eval_map {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (x : K _⦋n⦌) :
    U.eval K x ≫ U.map a trivial trivial = U.eval K (K.map a.op x) :=
  section_naturality _ _ _ _

@[reassoc (attr := simp)]
theorem eval_cell (x : K.N) : U.eval K x.simplex = U.cell K x := by
  have e : (U.universal K).app (op ⦋x.dim⦌) x.simplex = ⟨U.cell K x, U.cell_π K x⟩ :=
    Cells.assemble_app _ (fun {_ _} h => Subtype.ext (U.cell_map K h)) x
  exact congrArg (fun t : U.sections (U.cotensorπ K) _⦋x.dim⦌ => t.val) e

/-- Equality of maps to the cotensor is detected by their projections. -/
theorem cotensor_ext {r s : S ⟶ U.cotensor K} (e : r ≫ U.cotensorπ K = s ≫ U.cotensorπ K)
    (h : ∀ (n : ℕ) (x : K _⦋n⦌), r ≫ U.eval K x = s ≫ U.eval K x) : r = s := by
  let r' : Over.mk (r ≫ U.cotensorπ K) ⟶ (U.cellCone K).pt := Over.homMk r rfl
  let s' : Over.mk (r ≫ U.cotensorπ K) ⟶ (U.cellCone K).pt := Over.homMk s e.symm
  have he : r' = s' := (U.cellIsLimit K).hom_ext (fun x => by
    apply Over.OverMorphism.ext
    have e' := h x.unop.dim x.unop.simplex
    rw [U.eval_cell] at e'
    exact e')
  exact congrArg Over.Hom.left he

end EtaleDiagram

end EtaleHomotopy
