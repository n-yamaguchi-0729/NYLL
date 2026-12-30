/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Refinements
public import Nyll.ModuliOfCurves.Covers.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Approximation of cartesian covers along test diagrams

Fix a test and look at every way of mapping it into a chosen subdiagram.
A cartesian cover on the subdiagram pulls back to this test in several
ways. A change of model acts bijectively on the possible pullback
projections. Cofilteredness gives coherent projections on one scheme.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w v' w'

namespace Approximation

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {j : E ⥤ D}

variable (A : Cover (j ⋙ r)) {d : D} {T : Scheme.{u}} (π : T ⟶ r.obj d)

/-- The various identifications of a scheme with the pullback over a given model. -/
abbrev Projection (i : StructuredArrow d j) :=
  {p : T ⟶ A.total.obj i.right // IsPullback p π (A.proj.app i.right) (r.map i.hom)}

variable {i k l : StructuredArrow d j}

theorem base_comp (a : i ⟶ k) :
    r.map i.hom ≫ (j ⋙ r).map a.right = r.map k.hom :=
  (r.map_comp i.hom (j.map a.right)).symm.trans (congrArg r.map (StructuredArrow.w a))

/-- Send a projection to the one over a less refined model. -/
def transition (a : i ⟶ k) (p : Projection A π i) : Projection A π k :=
  ⟨p.val ≫ A.total.map a.right, by
    rw [← base_comp (r := r) a]
    exact p.property.paste_horiz (A.cartesian a.right)⟩

theorem transition_bijective (a : i ⟶ k) : Function.Bijective (transition A π a) := by
  constructor
  · intro p q h
    apply Subtype.ext
    exact (A.cartesian a.right).hom_ext (congrArg Subtype.val h)
      (p.property.w.trans q.property.w.symm)
  · intro q
    have e : IsPullback q.val π (A.proj.app k.right) (r.map i.hom ≫ (j ⋙ r).map a.right) :=
      Eq.mpr (congrArg (IsPullback q.val π (A.proj.app k.right)) (base_comp (r := r) a)) q.property
    have c : q.val ≫ A.proj.app k.right =
        (π ≫ r.map i.hom) ≫ (j ⋙ r).map a.right :=
      e.w.trans (Category.assoc _ _ _).symm
    let b := A.cartesian a.right
    let p := b.lift q.val (π ≫ r.map i.hom) c
    have b₁ : p ≫ A.total.map a.right = q.val := b.lift_fst _ _ _
    have b₂ : p ≫ A.proj.app i.right = π ≫ r.map i.hom := b.lift_snd _ _ _
    have pb : IsPullback p π (A.proj.app i.right) (r.map i.hom) := by
      refine IsPullback.of_right ?_ b₂ b
      rw [b₁]
      exact e
    exact ⟨⟨p, pb⟩, Subtype.ext b₁⟩

theorem transition_comp (a : i ⟶ k) (b : k ⟶ l) (p : Projection A π i) :
    transition A π (a ≫ b) p = transition A π b (transition A π a p) := by
  apply Subtype.ext
  change p.val ≫ A.total.map (a.right ≫ b.right) =
    (p.val ≫ A.total.map a.right) ≫ A.total.map b.right
  rw [A.total.map_comp, Category.assoc]

/-- A single finite étale scheme on a test, identified with the pullback from every model. -/
structure Value (d : D) where
  /-- Total space. -/
  obj : Scheme.{u}
  /-- Projection to the given test. -/
  proj : obj ⟶ r.obj d
  /-- The descended scheme is finite étale. -/
  finite : IsFiniteEtale proj
  /-- The projection to each model. -/
  atModel : ∀ i : StructuredArrow d j, Projection A proj i
  /-- A refinement changes only the presentation of a projection. -/
  compatible : ∀ {i k : StructuredArrow d j} (a : i ⟶ k),
    (atModel i).val ≫ A.total.map a.right = (atModel k).val

attribute [local instance] FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
  IsCofiltered.nonempty

/-- Descend the cover to a test with cofiltered approximations. -/
def value (d : D) [IsCofiltered (StructuredArrow d j)] : Value A d := by
  let i : StructuredArrow d j := Classical.arbitrary _
  let g := A.proj.app i.right
  let f := r.map i.hom
  let π := pullback.snd g f
  let p : Projection A π i := ⟨pullback.fst g f, IsPullback.of_hasPullback g f⟩
  let h := Refinements.compatible (Projection A π) (transition A π)
    (transition_bijective A π) (transition_comp A π) i p
  have hπ : IsFiniteEtale π :=
    MorphismProperty.pullback_snd (P := @IsFiniteEtale) g f (A.finiteEtale i.right)
  exact ⟨_, π, hπ, h.choose, fun a => congrArg Subtype.val (h.choose_spec.2 a)⟩

end Approximation

end Nyll.ModuliOfCurves.Comparison
