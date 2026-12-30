/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.SimplicialProduct

/-!
# Pullback of a hypercover along a map of simplicial schemes

The map from a hypercover to the constant one is special. Pulling this
map back along the constant hypercover of the source realizes the
ordinary bidegreewise fiber product. Any map of hypercovers over the
given base map factors uniquely through its projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X Y Z : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}
  {V W : SimplicialHypercover Y} {R : SimplicialHypercover Z}
  {f : X ⟶ Y} {g : Z ⟶ X} {k : Z ⟶ Y}

section FiberLift

variable (φ : U.Hom W f) (ψ : V.Hom W (𝟙 Y)) (h : ψ.IsSpecial)
  (a : R.Hom U g) (b : R.Hom V k)
  (e : ∀ s n, (a.app s).app n trivial ≫ (φ.app s).app n trivial =
    (b.app s).app n trivial ≫ (ψ.app s).app n trivial)

/-- The universal map to the fiber product, formed rowwise. -/
def fiberLift : R.Hom (fiberProduct φ ψ h) g where
  app s := EtaleDiagram.fiberLift (φ.app s) (ψ.app s) (a.app s) (b.app s)
    (fun n _ => e s n)
  naturality {s t} d n := by
    let r (i : SimplexCategoryᵒᵖ) := EtaleDiagram.fiberLift
      (φ.app i) (ψ.app i) (a.app i) (b.app i) (fun m _ => e i m)
    change (R.map d).app n trivial ≫ (r t).app n trivial =
      (r s).app n trivial ≫ (Fiber.operator φ ψ d).app n trivial
    apply EtaleDiagram.fiber_ext (φ.app t) (ψ.app t)
    · unfold r
      rw [Category.assoc, EtaleDiagram.fiberLift_fst, Category.assoc,
        Fiber.operator_fst, EtaleDiagram.fiberLift_fst_assoc, a.naturality]
    · unfold r
      rw [Category.assoc, EtaleDiagram.fiberLift_snd, Category.assoc,
        Fiber.operator_snd, EtaleDiagram.fiberLift_snd_assoc, b.naturality]

@[reassoc]
theorem fiberLift_fst (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    ((fiberLift φ ψ h a b e).app s).app n trivial ≫ ((fiberFst φ ψ h).app s).app n trivial =
      (a.app s).app n trivial :=
  EtaleDiagram.fiberLift_fst _ _ _ _ _ _ _

@[reassoc]
theorem fiberLift_snd (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    ((fiberLift φ ψ h a b e).app s).app n trivial ≫ ((fiberSnd φ ψ h).app s).app n trivial =
      (b.app s).app n trivial :=
  EtaleDiagram.fiberLift_snd _ _ _ _ _ _ _

end FiberLift

/-- Map of constant hypercovers attached to a map of simplicial schemes. -/
def constMap (f : X ⟶ Y) : (const X).Hom (const Y) f where
  app s :=
    { app := fun _ _ => f.app s
      w := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
  naturality d _ := f.naturality d

/-- Base change of an ordinary simplicial hypercover. -/
def pullbackAlong (f : X ⟶ Y) (V : SimplicialHypercover Y) : SimplicialHypercover X :=
  fiberProduct (constMap f) V.toBase V.isSpecial_toBase

/-- The projection over the original base map. -/
def pullbackProj (f : X ⟶ Y) (V : SimplicialHypercover Y) :
    (pullbackAlong f V).Hom V f :=
  fiberSnd (constMap f) V.toBase V.isSpecial_toBase

/-- The pullback square in every bidegree. -/
theorem isPullback_proj (f : X ⟶ Y) (V : SimplicialHypercover Y)
    (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    IsPullback (((pullbackProj f V).app s).app n trivial)
      (((pullbackAlong f V).row s).π n trivial) ((V.row s).π n trivial) (f.app s) := by
  change IsPullback (pullback.snd (f.app s) ((V.row s).π n trivial))
    (pullback.fst (f.app s) ((V.row s).π n trivial) ≫ 𝟙 _) _ _
  rw [Category.comp_id]
  exact (IsPullback.of_hasPullback _ _).flip

/-- Factor a map over `f` through the hypercover pulled back along `f`. -/
def Hom.intoPullback (φ : U.Hom V f) : U.Hom (pullbackAlong f V) (𝟙 X) :=
  fiberLift (constMap f) V.toBase V.isSpecial_toBase U.toBase φ
    (fun s n => ((φ.app s).w n trivial).symm)

@[reassoc]
theorem Hom.intoPullback_proj (φ : U.Hom V f) (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    (φ.intoPullback.app s).app n trivial ≫ ((pullbackProj f V).app s).app n trivial =
      (φ.app s).app n trivial :=
  fiberLift_snd _ _ _ _ _ _ _ _

theorem Hom.intoPullback_unique (φ : U.Hom V f)
    (ψ : U.Hom (pullbackAlong f V) (𝟙 X))
    (h : ∀ s n, (ψ.app s).app n trivial ≫ ((pullbackProj f V).app s).app n trivial =
      (φ.app s).app n trivial) : ψ = φ.intoPullback := by
  apply Hom.ext
  funext s
  apply EtaleDiagram.Hom.ext
  funext n hn
  apply (isPullback_proj f V s n).hom_ext
  · exact (h s n).trans (φ.intoPullback_proj s n).symm
  · exact ((ψ.app s).w n hn).trans ((φ.intoPullback.app s).w n hn).symm

end EtaleHomotopy.SimplicialHypercover
