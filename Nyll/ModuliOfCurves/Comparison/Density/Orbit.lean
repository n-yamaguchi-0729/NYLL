/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Density.Simultaneous
public import Nyll.ModuliOfCurves.Covers.FreeAction

/-!
# Orbit detection by disjoint copies of a local system
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

open scoped PreGaloisCategory

universe u v w s t

namespace FiberAction

open FiniteActions

variable {C : Type w} [Category.{v} C] {D : Type s} [Groupoid.{t} D]

/-- Membership in the orbit of a point under paths from the base. -/
def reachable (A : D ⥤ FintypeCat.{u}) {d : D} (x : A.obj d) (e : D) (y : A.obj e) : Prop :=
  ∃ f : d ⟶ e, A.map f x = y

theorem reachable_map (A : D ⥤ FintypeCat.{u}) {d e b : D} (x : A.obj d)
    (f : e ⟶ b) (y : A.obj e) :
    reachable A x b (A.map f y) ↔ reachable A x e y := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ≫ inv f, ?_⟩
    rw [A.map_comp, FintypeCat.comp_apply, hg, ← FintypeCat.comp_apply, ← A.map_comp,
      IsIso.hom_inv_id, A.map_id, FintypeCat.id_apply]
  · rintro ⟨g, rfl⟩
    exact ⟨g ≫ f, by rw [A.map_comp, FintypeCat.comp_apply]⟩

open Classical in
/-- Two parallel arrows can be combined by choosing the first on one
orbit and the second everywhere else. -/
def switchOnOrbit {A B : D ⥤ FintypeCat.{u}} {d : D}
    (x : A.obj d) (l r : A ⟶ B) : A ⟶ B where
  app e := FintypeCat.homMk fun y => if reachable A x e y then l.app e y else r.app e y
  naturality := by
    intro e b f
    apply FintypeCat.hom_ext
    intro y
    change (if reachable A x b (A.map f y) then l.app b (A.map f y)
      else r.app b (A.map f y)) =
      B.map f (if reachable A x e y then l.app e y else r.app e y)
    rw [reachable_map, apply_ite (B.map f), l.naturality_apply, r.naturality_apply]

variable (H : C ⥤ (D ⥤ FintypeCat.{u})) [H.Full] (d : D)
    {F : C ⥤ FintypeCat.{u}} (t : H ⋙ (evaluation D FintypeCat.{u}).obj d ≅ F)

open Classical in
private theorem switch_map {X Y : C} (x : F.obj X) (l r : X ⟶ Y) :
    ∃ f : X ⟶ Y, ∀ y : F.obj X,
      F.map f y = if reachable (H.obj X) (t.inv.app X x) d (t.inv.app X y)
        then F.map l y else F.map r y := by
  obtain ⟨f, hf⟩ := H.map_surjective (switchOnOrbit (t.inv.app X x) (H.map l) (H.map r))
  refine ⟨f, fun y => ?_⟩
  apply (FintypeCat.equivEquivIso.symm (t.app Y)).symm.injective
  change t.inv.app Y (F.map f y) = t.inv.app Y _
  rw [apply_ite (t.inv.app Y), t.inv.naturality_apply, t.inv.naturality_apply,
    t.inv.naturality_apply]
  change (H.map f).app d (t.inv.app X y) = _
  rw [hf]
  rfl

variable [HasFiniteCoproducts C] [PreservesFiniteCoproducts F]

/-- An automorphism of the algebraic fiber cannot move a point out of
its orbit. A map to two copies of the object detects this orbit. -/
theorem reachable_aut (σ : Aut F) (X : C) (x : F.obj X) :
    reachable (H.obj X) (t.inv.app X x) d (t.inv.app X (σ.asIso.hom.app X x)) := by
  classical
  let B := ULift.{u} Bool
  let l := copy B X ⟨true⟩
  let r := copy B X ⟨false⟩
  obtain ⟨f, hf⟩ := switch_map H d t x l r
  have hx : reachable (H.obj X) (t.inv.app X x) d (t.inv.app X x) :=
    ⟨𝟙 d, by rw [(H.obj X).map_id, FintypeCat.id_apply]⟩
  have hl := hf x
  rw [ite_eq_left hx] at hl
  by_contra h
  have hr := hf (σ.asIso.hom.app X x)
  rw [ite_eq_right h] at hr
  have he := congrArg (σ.asIso.hom.app (copies B X)) hl
  rw [σ.asIso.hom.naturality_apply, σ.asIso.hom.naturality_apply, hr] at he
  let y := σ.asIso.hom.app X x
  have hh : (⟨⟨false⟩, y⟩ : (_ : B) × (F.obj X : Type u)) = ⟨⟨true⟩, y⟩ := by
    apply (copyEquiv B F X).injective
    rw [copyEquiv_apply, copyEquiv_apply]
    exact he
  exact Bool.false_ne_true (congrArg (fun a => a.fst.down) hh)

variable [HasFiniteLimits C] [PreservesFiniteLimits F]

/-- A full realization in finite local systems gives a dense action of
loops. The base groupoid need not be connected. -/
theorem dense_of_full (m : Aut d → Aut F)
    (hm : ∀ (g : Aut d) (X : C) (x : F.obj X),
      t.inv.app X ((m g).asIso.hom.app X x) =
        (H.obj X).map g.asIso.hom (t.inv.app X x)) : DenseRange m := by
  apply denseRange F
  intro σ X x
  obtain ⟨f, hf⟩ := reachable_aut H d t σ X x
  refine ⟨.of (asIso f), ?_⟩
  apply (FintypeCat.equivEquivIso.symm (t.app X)).symm.injective
  exact (hm (.of (asIso f)) X x).trans hf

end FiberAction

end Nyll.ModuliOfCurves.Comparison
