/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Orbifold
public import Mathlib.CategoryTheory.Quotient

/-!
# Paths in a quotient by a nondiscrete group

Start with the groupoid of paths and changes of marking. A continuous
variation of the change of marking transports its initial point in the
parameter space. Identify paths differing by such transport. We describe
the allowed one-parameter families explicitly, so smooth isotopies can
be used without choosing a topology on a space of smooth maps.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Orbifold

open CategoryTheory
open scoped unitInterval

universe u v

variable {G : Type u} [Group G] (T : Type v) [TopologicalSpace T]
  [MulAction G T] [ContinuousConstSMul G T] (P : Set (I → G))

/-- Vary the identifying transformation through a family in `P`; traverse
the associated path of initial points before traversing the second path. -/
def slide : HomRel (Paths G T) := fun {x y} f g =>
  let x₀ : T := x.fiber.as
  let y₀ : T := y.fiber.as
  let a : G := f.base
  let b : G := g.base
  let p : Path.Homotopic.Quotient (a • x₀) y₀ := f.fiber
  let q : Path.Homotopic.Quotient (b • x₀) y₀ := g.fiber
  ∃ w : I → G, w ∈ P ∧ w 0 = a ∧ w 1 = b ∧
    ∃ γ : Path (a • x₀) (b • x₀),
      (∀ t, γ t = w t • x₀) ∧ p = (Path.Homotopic.Quotient.mk γ).trans q

/-- Paths with changes of marking, modulo the isotopy relations. -/
abbrev IsotopyPaths := CategoryTheory.Quotient (slide T P)

/-- A parameter gives a base point in the quotient. -/
abbrev lifted (x : T) : IsotopyPaths T P :=
  (CategoryTheory.Quotient.functor (slide T P)).obj (point G T x)

variable {H : Type u} [Group H] (ρ : G →* H)

/-- Projection to a group of components of the transformations. -/
def componentFunctor (hp : ∀ w ∈ P, ρ (w 0) = ρ (w 1)) :
    IsotopyPaths T P ⥤ SingleObj H :=
  CategoryTheory.Quotient.lift (slide T P) (projection G T ⋙ SingleObj.mapHom G H ρ) (by
    rintro x y f g ⟨w, hw, ha, hb, -⟩
    exact (congrArg ρ ha.symm).trans ((hp w hw).trans (congrArg ρ hb)))

variable [SimplyConnectedSpace T]

theorem slide_of_family (hc : ∀ w ∈ P, ∀ x : T, Continuous fun t => w t • x)
    {x y : Paths G T} (f g : x ⟶ y)
    (h : ∃ w ∈ P, w 0 = f.base ∧ w 1 = g.base) : slide T P f g := by
  obtain ⟨w, hw, ha, hb⟩ := h
  let x₀ : T := x.fiber.as
  let a : G := f.base
  let b : G := g.base
  let γ : Path (a • x₀) (b • x₀) :=
    { toFun := fun t => w t • x₀
      continuous_toFun := hc w hw _
      source' := congrArg (fun a : G => a • x₀) ha
      target' := congrArg (fun a : G => a • x₀) hb }
  refine ⟨w, hw, ha, hb, γ, fun _ => rfl, ?_⟩
  exact @Subsingleton.elim (Path.Homotopic.Quotient (a • x₀) (show T from y.fiber.as))
    (inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (a • x₀) (show T from y.fiber.as)))) _ _

/-- On a simply connected parameter space, the arrows of the quotient
are classified by path components of the transformations. -/
theorem componentFunctor_equivalence
    (hp : ∀ w ∈ P, ρ (w 0) = ρ (w 1))
    (hc : ∀ w ∈ P, ∀ x : T, Continuous fun t => w t • x)
    (hs : Function.Surjective ρ)
    (hi : ∀ a b, ρ a = ρ b → ∃ w ∈ P, w 0 = a ∧ w 1 = b) :
    (componentFunctor T P ρ hp).IsEquivalence where
  faithful := by
    constructor
    rintro ⟨a⟩ ⟨b⟩ f g h
    let L := CategoryTheory.Quotient.functor (slide T P)
    obtain ⟨f, rfl⟩ := L.map_surjective (show L.obj a ⟶ L.obj b from f)
    obtain ⟨g, rfl⟩ := L.map_surjective (show L.obj a ⟶ L.obj b from g)
    exact CategoryTheory.Quotient.sound _ (slide_of_family T P hc f g (hi f.base g.base h))
  full := by
    constructor
    rintro ⟨a⟩ ⟨b⟩ u
    obtain ⟨g, hg⟩ := hs u
    obtain ⟨f, hf⟩ := (projection G T).map_surjective
      (show (projection G T).obj a ⟶ (projection G T).obj b from g)
    exact ⟨(CategoryTheory.Quotient.functor (slide T P)).map f, (congrArg ρ hf).trans hg⟩
  essSurj := ⟨fun _ => ⟨lifted T P (Classical.arbitrary T), ⟨Iso.refl _⟩⟩⟩

end Nyll.ModuliOfCurves.Orbifold
