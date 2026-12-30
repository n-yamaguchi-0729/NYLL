/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Diagram
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Simplicial sets of sections

An augmented diagram gives a simplicial set on every test scheme over the
base. Pullback in the test scheme and postcomposition with a map of diagrams
are simplicial maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y S T : Scheme.{u}} (U : EtaleDiagram X allDegrees) (p : S ⟶ X)

/-- The simplices over a given test scheme in a fixed degree. -/
abbrev Section (n : ℕ) := {t : S ⟶ U.obj n trivial // t ≫ U.π n trivial = p}

/-- The simplicial set of sections over the test map `p`. -/
def sections : SSet.{u} where
  obj n := U.Section p n.unop.len
  map {n m} a := TypeCat.ofHom fun x =>
    ⟨x.val ≫ U.map a.unop trivial trivial, by rw [Category.assoc, map_π, x.property]⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change x.val ≫ U.map (𝟙 ⦋n.unop.len⦌) trivial trivial = x.val
    rw [U.map_id, Category.comp_id]
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change x.val ≫ U.map (b.unop ≫ a.unop) trivial trivial =
      (x.val ≫ U.map a.unop trivial trivial) ≫ U.map b.unop trivial trivial
    rw [U.map_comp _ _ trivial trivial trivial, Category.assoc]

/-- The simplicial action on a section is composition with the simplex operator. -/
theorem sections_map_val {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (x : U.sections p _⦋n⦌) :
    ((U.sections p).map a.op x).val = x.val ≫ U.map a trivial trivial := rfl

/-- Pullback of sections along a map of test schemes. -/
def precomp (g : T ⟶ S) : U.sections p ⟶ U.sections (g ≫ p) where
  app n := TypeCat.ofHom fun x => ⟨g ≫ x.val, by rw [Category.assoc, x.property]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Category.assoc g x.val _).symm

variable {U} {V : EtaleDiagram Y allDegrees} {f : X ⟶ Y}

/-- Postcomposition of sections by a map of diagrams over a base map. -/
def Hom.postcomp (φ : U.Hom V f) (p : S ⟶ X) : U.sections p ⟶ V.sections (p ≫ f) where
  app n := TypeCat.ofHom fun x =>
    ⟨x.val ≫ φ.app n.unop.len trivial, by rw [Category.assoc, φ.w, ← Category.assoc, x.property]⟩
  naturality n m a := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change (x.val ≫ U.map a.unop trivial trivial) ≫ φ.app m.unop.len trivial =
      (x.val ≫ φ.app n.unop.len trivial) ≫ V.map a.unop trivial trivial
    rw [Category.assoc, φ.naturality, Category.assoc]

/-- A map into a simplicial set of sections respects the action on individual sections. -/
@[reassoc]
theorem section_naturality {K : SSet.{u}} (g : K ⟶ U.sections p)
    {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (x : K _⦋n⦌) :
    (g.app (op ⦋n⦌) x).val ≫ U.map a trivial trivial = (g.app (op ⦋m⦌) (K.map a.op x)).val := by
  have e := ConcreteCategory.congr_hom (g.naturality a.op).symm x
  exact congrArg (fun z : U.sections p _⦋m⦌ => z.val) e

end EtaleDiagram

end EtaleHomotopy
