/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Cotensor

/-!
# The universal property of the scheme of simplicial maps

A map from a test scheme to the cotensor amounts to a simplicial map to
the sections on the test scheme. We give the lifting operation and its
compatibility with evaluation on every simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X S : Scheme.{u}} {U : EtaleDiagram X allDegrees}
  {K : SSet.{u}} [K.Finite] [K.Nonsingular] (p : S ⟶ X) (v : K ⟶ U.sections p)

/-- The cone of sections induced by a simplicial map. -/
def sectionCone : Cone (U.cellDiagram K ⋙ Scheme.Etale.forget X) where
  pt := Over.mk p
  π :=
    { app := fun x => Over.homMk (v.app (op ⦋x.unop.dim⦌) x.unop.simplex).val
        (v.app (op ⦋x.unop.dim⦌) x.unop.simplex).property
      naturality := fun x y a => by
        apply Over.OverMorphism.ext
        refine (Category.id_comp _).trans ?_
        have h := section_naturality p v (SSet.N.monoOfLE (leOfHom a.unop)) x.unop.simplex
        rw [SSet.N.map_monoOfLE] at h
        exact h.symm }

/-- Classify the simplicial map by a morphism of schemes. -/
def cotensorLift : S ⟶ U.cotensor K := ((U.cellIsLimit K).lift (sectionCone p v)).left

@[reassoc (attr := simp)]
theorem cotensorLift_π : cotensorLift p v ≫ U.cotensorπ K = p :=
  Over.w ((U.cellIsLimit K).lift (sectionCone p v))

@[reassoc (attr := simp)]
theorem cotensorLift_cell (x : K.N) :
    cotensorLift p v ≫ U.cell K x = (v.app (op ⦋x.dim⦌) x.simplex).val :=
  congrArg Over.Hom.left ((U.cellIsLimit K).fac (sectionCone p v) (op x))

@[reassoc (attr := simp)]
theorem cotensorLift_eval {n : ℕ} (z : K _⦋n⦌) :
    cotensorLift p v ≫ U.eval K z = (v.app (op ⦋n⦌) z).val := by
  obtain ⟨m, a, _, y, rfl⟩ := K.exists_nonDegenerate z
  rw [← eval_map, ← Category.assoc, ← section_naturality]
  exact congrArg (· ≫ U.map a trivial trivial) ((congrArg (cotensorLift p v ≫ ·)
    (U.eval_cell K (SSet.N.mk y.val y.property))).trans
      (cotensorLift_cell p v (SSet.N.mk y.val y.property)))

variable (U K) {L : SSet.{u}} [L.Finite] [L.Nonsingular]

/-- Contravariant action on the shape. -/
def cotensorRestrict (a : L ⟶ K) : U.cotensor K ⟶ U.cotensor L :=
  cotensorLift (U.cotensorπ K) (a ≫ U.universal K)

@[reassoc (attr := simp)]
theorem cotensorRestrict_π (a : L ⟶ K) :
    U.cotensorRestrict K a ≫ U.cotensorπ L = U.cotensorπ K :=
  cotensorLift_π _ _

@[reassoc (attr := simp)]
theorem cotensorRestrict_eval (a : L ⟶ K) {n : ℕ} (z : L _⦋n⦌) :
    U.cotensorRestrict K a ≫ U.eval L z = U.eval K (a.app (op ⦋n⦌) z) :=
  cotensorLift_eval _ _ _

variable {U} {Y : Scheme.{u}} {V : EtaleDiagram Y allDegrees} {f : X ⟶ Y}

/-- Covariant action of a map of diagrams, over an arbitrary base map. -/
def Hom.cotensorMap (φ : U.Hom V f) : U.cotensor K ⟶ V.cotensor K :=
  cotensorLift (U.cotensorπ K ≫ f) (U.universal K ≫ φ.postcomp (U.cotensorπ K))

@[reassoc (attr := simp)]
theorem Hom.cotensorMap_π (φ : U.Hom V f) :
    φ.cotensorMap K ≫ V.cotensorπ K = U.cotensorπ K ≫ f :=
  cotensorLift_π _ _

@[reassoc (attr := simp)]
theorem Hom.cotensorMap_eval (φ : U.Hom V f) {n : ℕ} (z : K _⦋n⦌) :
    φ.cotensorMap K ≫ V.eval K z = U.eval K z ≫ φ.app n trivial :=
  cotensorLift_eval _ _ _

end EtaleDiagram

end EtaleHomotopy
