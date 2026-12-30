/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Rigidification

/-!
# Lifting maps to the rigidification

A marked map from a connected scheme factors through the copy of the
target component selected by its marked point. For a locally noetherian
source we glue these factorizations over its disjoint components.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover.IsRigidification

variable {P : PointFamily.{u}} {U V X T : Scheme.{u}} [IsLocallyNoetherian X]
  {r : U ⟶ X} {p : V ⟶ X} {l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ V)}
  {a : RigidCover P r} {g : U ⟶ V}

/-- Unique factorization for a preconnected scheme carrying one marked point. -/
theorem existsUnique_lift_of_point (h : IsRigidification p l a g)
    [PreconnectedSpace T] (k : T ⟶ V) {i : P.ι} (t : P.spec i ⟶ T) (x : P.spec i ⟶ X)
    (hk : t ≫ k = l x) :
    ∃! u : T ⟶ U, u ≫ g = k ∧ t ≫ u = a.lift x := by
  have := a.isLocallyNoetherian
  let A := a.component ⟨i, x⟩
  let j := A.ι ≫ g
  have : IsOpenImmersion j := h.open_immersion ⟨i, x⟩
  have hr : Set.range k ⊆ Set.range j := by
    rw [show Set.range j = connectedComponent (l x (P.pt i)) from h.range ⟨i, x⟩]
    apply (isPreconnected_range k.continuous).subset_connectedComponent
    exact ⟨t (P.pt i), by rw [← Scheme.Hom.comp_apply, hk]⟩
  let v := IsOpenImmersion.lift j k hr
  have hv : v ≫ j = k := IsOpenImmersion.lift_fac _ _ _
  let s : P.spec i ⟶ (A : Scheme.{u}) :=
    liftToComponent (a.lift x) _ ⟨P.pt i, rfl⟩
  have hs : s ≫ A.ι = a.lift x := liftToComponent_ι _ _ _
  have ht : t ≫ v = s := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hv, hk]
    exact (h.lift_comp x).symm.trans ((congrArg (· ≫ g) hs.symm).trans
      (Category.assoc s A.ι g))
  have hu : (v ≫ A.ι) ≫ g = k := (Category.assoc v A.ι g).trans hv
  have hx : t ≫ v ≫ A.ι = a.lift x := by rw [← Category.assoc, ht, hs]
  refine ⟨v ≫ A.ι, ⟨hu, hx⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have := a.etale
  have := a.separated
  exact etale_hom_ext_of_point (p := k ≫ p) (q := r)
    (by rw [← h.comm, ← Category.assoc, hw])
    (by rw [← h.comm, ← Category.assoc, hu]) t (hw'.trans hx.symm)

/-- For a source with one point marking each component, a map realizing
the prescribed lifts at those points factors uniquely as a marked map. -/
theorem existsUnique_lift_to (h : IsRigidification p l a g)
    [IsLocallyNoetherian T] {J : Type u} (m : J → P.Point T)
    (hm : Function.Bijective (fun j => ConnectedComponents.mk (P.image (m j))))
    (k : T ⟶ V) (b : ∀ j, P.spec (m j).1 ⟶ X)
    (hk : ∀ j, (m j).2 ≫ k = l (b j)) :
    ∃! u : T ⟶ U, u ≫ g = k ∧ ∀ j, (m j).2 ≫ u = a.lift (b j) := by
  let C (j : J) := componentOpen (P.image (m j))
  let t (j : J) : P.spec (m j).1 ⟶ (C j : Scheme.{u}) :=
    liftToComponent (m j).2 _ ⟨P.pt (m j).1, rfl⟩
  have ht (j : J) : t j ≫ (C j).ι = (m j).2 := liftToComponent_ι _ _ _
  have hex (j : J) := (h.existsUnique_lift_of_point ((C j).ι ≫ k) (t j) (b j)
    (by rw [← Category.assoc, ht, hk])).exists
  choose v hv hv' using hex
  obtain ⟨hc⟩ := isColimit_components (fun j => P.image (m j)) hm
  let u := Cofan.IsColimit.desc hc v
  have hu (j : J) : (C j).ι ≫ u = v j := Cofan.IsColimit.fac hc v j
  have he : u ≫ g = k := by
    apply Cofan.IsColimit.hom_ext hc
    intro j
    change (C j).ι ≫ u ≫ g = (C j).ι ≫ k
    rw [← Category.assoc, hu, hv]
  have he' (j : J) : (m j).2 ≫ u = a.lift (b j) := by
    conv_lhs => rw [← ht j]
    rw [Category.assoc, hu, hv']
  refine ⟨u, ⟨he, he'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have := a.etale
  have := a.separated
  exact etale_hom_ext_of_components (p := k ≫ p) (q := r) m hm.surjective
    (by rw [← h.comm, ← Category.assoc, hw])
    (by rw [← h.comm, ← Category.assoc, he]) (fun j => (hw' j).trans (he' j).symm)

/-- Universal property of rigidification when the prescribed base points
are obtained by projecting the marked source points. -/
theorem existsUnique_lift (h : IsRigidification p l a g)
    [IsLocallyNoetherian T] {J : Type u} (m : J → P.Point T)
    (hm : Function.Bijective (fun j => ConnectedComponents.mk (P.image (m j))))
    (k : T ⟶ V) (hk : ∀ j, (m j).2 ≫ k = l ((m j).2 ≫ k ≫ p)) :
    ∃! u : T ⟶ U, u ≫ g = k ∧ ∀ j, (m j).2 ≫ u = a.lift ((m j).2 ≫ k ≫ p) :=
  h.existsUnique_lift_to m hm k (fun j => (m j).2 ≫ k ≫ p) hk

end RigidCover.IsRigidification

end EtaleHomotopy
