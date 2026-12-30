/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Limit

/-!
# Universal property of rigid limits

Isaksen, *Étale Realization on the A¹-Homotopy Theory of Schemes*,
Proposition 5.10. For rigid maps, commutativity of the diagram of
base maps forces all the remaining compatibility conditions. The
factorization also works for marked lifts with a base map starting
on the source total space.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace EtaleHomotopy

namespace RigidCoverDiagram.IsRigidLimit

variable {P : PointFamily.{u}} {J : Type v} [SmallCategory J]
  {U X : J ⥤ Scheme.{u}} {p : U ⟶ X}
  [HasLimit U] [HasLimit X] [IsLocallyNoetherian (limit X)]
  {a : RigidCoverDiagram P p} {W : Scheme.{u}} {r : W ⟶ limit X}
  {c : RigidCover P r} {g : W ⟶ limit U}

/-- A rigid limit is universal for the family of all projections from
the ordinary limit of the bases. -/
theorem isFamilyOver (h : a.IsRigidLimit c g) :
    c.IsFamilyOver a.cover (limit.π X) (fun j => g ≫ limit.π U j) := by
  refine ⟨h.proj, ?_⟩
  intro T S _ s e d k hk
  have hw {i j : J} (f : i ⟶ j) : k i ≫ U.map f = k j := by
    have h' := (hk i).comp (a.isHom f)
    rw [Category.assoc, limit.w] at h'
    exact h'.unique (hk j)
  let cone : Cone U :=
    { pt := T
      π :=
        { app := k
          naturality := by
            intro i j f
            simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp, hw] } }
  let b := limit.lift U cone
  have hb (j : J) : b ≫ limit.π U j = k j := limit.lift_π cone j
  have hb' : b ≫ limMap p = d := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, limMap_π, ← Category.assoc, hb, (hk j).comm]
  have hm {i : P.ι} (x : P.spec i ⟶ S) : e.lift x ≫ b = a.limitLift (e.lift x ≫ d) := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, hb, (hk j).lift_comp, a.limitLift_π, Category.assoc]
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h.rigidification.existsUnique_markedLift e d b hb' hm
  exact ⟨t, ⟨ht, fun j => by rw [← Category.assoc, ht', hb]⟩, fun _ h' => h'.1.unique ht⟩

/-- For a fixed base map, any family of rigid maps to the terms of the
diagram has a unique factorization through the rigid limit. -/
theorem existsUnique_lift (h : a.IsRigidLimit c g)
    {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}
    (e : RigidCover P s) (d : S ⟶ limit X) (k : ∀ j, T ⟶ U.obj j)
    (hk : ∀ j, e.IsHom (a.cover j) (d ≫ limit.π X j) (k j)) :
    ∃! t : T ⟶ W, e.IsHom c d t ∧ ∀ j, t ≫ g ≫ limit.π U j = k j :=
  h.isFamilyOver.existsUnique_lift e d k hk

/-- Isaksen, Proposition 5.10. A compatible family of rigid maps out of
one cover determines a unique pair of maps to the limit of the bases
and the rigid limit of the total spaces. -/
theorem existsUnique_map (h : a.IsRigidLimit c g) (d : Cone X)
    [IsLocallyNoetherian d.pt] {T : Scheme.{u}} {s : T ⟶ d.pt}
    (e : RigidCover P s) (k : ∀ j, T ⟶ U.obj j)
    (hk : ∀ j, e.IsHom (a.cover j) (d.π.app j) (k j)) :
    ∃! m : (d.pt ⟶ limit X) × (T ⟶ W),
      e.IsHom c m.1 m.2 ∧ (∀ j, m.1 ≫ limit.π X j = d.π.app j) ∧
        ∀ j, m.2 ≫ g ≫ limit.π U j = k j := by
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h.existsUnique_lift e (limit.lift X d) k
    (fun j => by rw [limit.lift_π]; exact hk j)
  refine ⟨(limit.lift X d, t), ⟨ht, limit.lift_π d, ht'⟩, ?_⟩
  rintro ⟨b, u⟩ ⟨hu, hb, _⟩
  have he : b = limit.lift X d := limit.hom_ext (fun j => (hb j).trans (limit.lift_π d j).symm)
  subst b
  exact Prod.ext rfl (hu.unique ht)

end RigidCoverDiagram.IsRigidLimit

end EtaleHomotopy
