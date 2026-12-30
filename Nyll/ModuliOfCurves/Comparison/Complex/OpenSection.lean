/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.SchemeConnected
public import Nyll.ModuliOfCurves.Comparison.Complex.EtaleBijective
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# Algebraizing a section preserved by continuation
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Point

variable {X Y : Scheme.{0}}

theorem open_of_joined {r : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType r] [IsAffine X]
    (P : Point r → Prop) (h : ∀ x y, Joined x y → P x → P y) :
    ∃ U : X.Opens, ∀ x : Point r, x.closed.val ∈ U ↔ P x := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian r
  have : LocallyConnectedSpace X :=
    TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace _
      (isLocallyNoetherianSpace_of_isLocallyNoetherian X)
  let U : X.Opens := ⟨⋃ x ∈ {x | P x}, connectedComponent x.closed.val,
    isOpen_biUnion fun _ _ => isOpen_connectedComponent⟩
  refine ⟨U, fun x => ⟨?_, fun hx => Set.mem_biUnion hx mem_connectedComponent⟩⟩
  intro hx
  obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp hx
  exact h y x (joined_of_component y x he) hy

/-- A path-invariant choice of exactly one rational lift per rational
point of an étale map with affine total space defines an algebraic section. -/
theorem section_of_joined (r : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType r]
    [IsAffine Y] (p : Y ⟶ X) [Etale p] (P : Point (p ≫ r) → Prop)
    (h : ∀ x y, Joined x y → P x → P y)
    (uniq : ∀ x : Point r, ∃! y : Point (p ≫ r), push p rfl y = x ∧ P y) :
    ∃ (a : X ⟶ Y) (e : a ≫ p = 𝟙 X), ∀ x : Point r,
      P (push a (by rw [← Category.assoc, e, Category.id_comp]) x) := by
  obtain ⟨U, hU⟩ := open_of_joined P h
  let q := U.ι ≫ p
  let j := push U.ι (s := p ≫ r) (Category.assoc U.ι p r)
  have he (w : Point (q ≫ r)) :
      push p (s := r) rfl (j w) = push q rfl w :=
    Point.ext (Category.assoc _ _ _)
  have hP (w : Point (q ≫ r)) : P (j w) :=
    (hU _).mp ((w.val (IsLocalRing.closedPoint ℂ)).property)
  have hq : IsIso q := by
    apply isIso_of_bijective r q
    constructor
    · intro x y hxy
      have k : j x = j y :=
        (uniq _).unique ⟨he x, hP x⟩ ⟨(he y).trans hxy.symm, hP y⟩
      exact Point.ext ((cancel_mono U.ι).mp (congrArg Point.val k))
    · intro x
      obtain ⟨y, ⟨hy, hk⟩, _⟩ := uniq x
      have inc : Set.range y.val ⊆ Set.range U.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
        exact (hU y).mpr hk
      let a := IsOpenImmersion.lift U.ι y.val inc
      have ha : a ≫ U.ι = y.val := IsOpenImmersion.lift_fac _ _ _
      have e : a ≫ q = x.val :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) ha).trans (congrArg Point.val hy))
      exact ⟨⟨a, by rw [← Category.assoc, e, x.over]⟩, Point.ext e⟩
  let a := inv q ≫ U.ι
  have ea : a ≫ p = 𝟙 X := (Category.assoc _ _ _).trans (IsIso.inv_hom_id q)
  refine ⟨a, ea, fun x => (hU _).mp ?_⟩
  exact (((x.val ≫ inv q) (IsLocalRing.closedPoint ℂ)).property)

end Point

end Nyll.ModuliOfCurves.Comparison
