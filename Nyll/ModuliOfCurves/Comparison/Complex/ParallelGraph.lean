/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.OpenSection
public import Nyll.ModuliOfCurves.Comparison.Continuation

/-!
# The graph of a parallel family of fiber maps
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Point

variable {X : Scheme.{0}}
    {r : X ⟶ Spec (.of ℂ)} {A B : FiniteEtale X}

/-- Turn a family of ordinary fiber maps into a function on rational points. -/
def onTotal (α : ∀ x : Point r, Above A x → Above B x) (y : Point (A.hom ≫ r)) :
    Point (B.hom ≫ r) :=
  (α (project r A y) ⟨y, rfl⟩).val

theorem onTotal_apply (α : ∀ x : Point r, Above A x → Above B x)
    (x : Point r) (u : Above A x) : onTotal α u.val = (α x u).val := by
  obtain ⟨y, rfl⟩ := u
  rfl

theorem project_onTotal (α : ∀ x : Point r, Above A x → Above B x) (y : Point (A.hom ≫ r)) :
    project r B (onTotal α y) = project r A y :=
  (α (project r A y) ⟨y, rfl⟩).property

variable [IsAffine X] [LocallyConnectedSpace X]

/-- Compatibility with path lifting forces membership in the graph
to propagate along paths of pairs over the base. -/
theorem graph_of_joined (α : ∀ x : Point r, Above A x → Above B x)
    (hα : ∀ {x y : Point r} (γ : Path.Homotopic.Quotient x y) (u : Above A x),
      α y ((covering r A).monodromy γ u) = (covering r B).monodromy γ (α x u))
    {W : Type*} [TopologicalSpace W] (f : C(W, Point (A.hom ≫ r)))
    (g : C(W, Point (B.hom ≫ r))) (h : ∀ z, project r B (g z) = project r A (f z))
    (x y : W) (hj : Joined x y) (hx : onTotal α (f x) = g x) :
    onTotal α (f y) = g y := by
  obtain ⟨c⟩ := hj
  let b : C(W, Point r) := ⟨fun z => project r A (f z), (covering r A).continuous.comp f.continuous⟩
  let γ := c.map b.continuous
  let u : Above A (b x) := ⟨f x, rfl⟩
  let v : Above A (b y) := ⟨f y, rfl⟩
  have hf : (covering r A).monodromy (.mk γ) u = v := by
    apply Subtype.ext
    exact ((covering r A).monodromy_eq_apply_one (Γ := f.comp c.toContinuousMap)
      (γ := γ) (e := u) rfl (congrArg f c.source)).trans (congrArg f c.target)
  have hg : ((covering r B).monodromy (.mk γ) (α (b x) u)).val = g y := by
    have he : project r B ∘ g.comp c.toContinuousMap = γ := funext fun t => h (c t)
    have h0 : (g.comp c.toContinuousMap) 0 = (α (b x) u).val :=
      (congrArg g c.source).trans hx.symm
    exact ((covering r B).monodromy_eq_apply_one (Γ := g.comp c.toContinuousMap)
      (γ := γ) (e := α (b x) u) he h0).trans (congrArg g c.target)
  have eq := hα (.mk γ) u
  rw [hf] at eq
  exact (congrArg Subtype.val eq).trans hg

/-- A parallel family of maps of the fibers of two finite étale covers
of an affine complex scheme of finite type is induced by an algebraic map.
The graph is a union of Zariski components in the fiber product. -/
theorem algebraize_parallel [LocallyOfFiniteType r]
    (α : ∀ x : Point r, Above A x → Above B x)
    (hα : ∀ {x y : Point r} (γ : Path.Homotopic.Quotient x y) (u : Above A x),
      α y ((covering r A).monodromy γ u) = (covering r B).monodromy γ (α x u)) :
    ∃ a : A ⟶ B, ∀ u : Point (A.hom ≫ r), u.val ≫ a.left = (onTotal α u).val := by
  let W := pullback A.hom B.hom
  let p := pullback.fst A.hom B.hom
  let q := pullback.snd A.hom B.hom
  have hq : q ≫ B.hom ≫ r = p ≫ A.hom ≫ r := (pullback.condition_assoc r).symm
  let f : C(Point (p ≫ A.hom ≫ r), Point (A.hom ≫ r)) :=
    ⟨push p rfl, continuous_push _ _⟩
  let g : C(Point (p ≫ A.hom ≫ r), Point (B.hom ≫ r)) :=
    ⟨push q hq, continuous_push _ _⟩
  have he (z : Point (p ≫ A.hom ≫ r)) : project r B (g z) = project r A (f z) := by
    apply Point.ext
    change (z.val ≫ q) ≫ B.hom = (z.val ≫ p) ≫ A.hom
    rw [Category.assoc, Category.assoc, pullback.condition]
  have unique (u : Point (A.hom ≫ r)) :
      ∃! z : Point (p ≫ A.hom ≫ r), f z = u ∧ onTotal α (f z) = g z := by
    let y := onTotal α u
    have eq : u.val ≫ A.hom = y.val ≫ B.hom := congrArg Point.val (project_onTotal α u).symm
    let l := pullback.lift u.val y.val eq
    have hl : l ≫ p = u.val := pullback.lift_fst _ _ _
    have hr : l ≫ q = y.val := pullback.lift_snd _ _ _
    let z : Point (p ≫ A.hom ≫ r) :=
      ⟨l, by rw [← Category.assoc, hl, u.over]⟩
    have hz : f z = u := Point.ext hl
    refine ⟨z, ⟨hz, (congrArg (onTotal α) hz).trans (Point.ext hr).symm⟩, ?_⟩
    rintro w ⟨hw, hk⟩
    apply Point.ext
    apply pullback.hom_ext
    · exact (congrArg Point.val hw).trans hl.symm
    · rw [hw] at hk
      exact (congrArg Point.val hk.symm).trans hr.symm
  have : IsAffine A.left := isAffine_of_isAffineHom (Y := X) A.hom
  have : IsFinite p := inferInstanceAs (IsFinite (pullback.fst A.hom B.hom))
  have : IsAffine W := isAffine_of_isAffineHom (Y := A.left) p
  obtain ⟨s, hs, h⟩ := section_of_joined (A.hom ≫ r) p (fun z => onTotal α (f z) = g z)
    (graph_of_joined α hα f g he) unique
  have eq : (s ≫ q) ≫ B.hom = A.hom := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]
  refine ⟨MorphismProperty.Over.homMk (s ≫ q) eq, fun u => ?_⟩
  let z := push s (s := p ≫ A.hom ≫ r)
    (by rw [← Category.assoc, hs, Category.id_comp]) u
  have hf : f z = u := Point.ext ((Category.assoc _ _ _).trans
    ((congrArg (u.val ≫ ·) hs).trans (Category.comp_id _)))
  have hu : onTotal α (f z) = g z := h u
  rw [hf] at hu
  exact (Category.assoc _ _ _).symm.trans (congrArg Point.val hu.symm)

end Point

end Nyll.ModuliOfCurves.Comparison
