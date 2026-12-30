/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Points.Basic
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Sufficient families of geometric points

One common small family works for every scheme in a small diagram, including
all levels of a simplicial scheme, and remains sufficient on the small étale sites.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.PointFamily

variable {P : PointFamily.{u}} {X Y : Scheme.{u}}

/-- A family containing a separable closure of every residue field of the diagram. -/
def ofSchemes {ι : Type u} (X : ι → Scheme.{u}) : PointFamily.{u} where
  ι := Σ i, (X i).carrier
  Ω a := SeparableClosure ((X a.1).residueField a.2)

/-- A single family suffices simultaneously for all the schemes in the diagram. -/
theorem covers_ofSchemes {ι : Type u} (X : ι → Scheme.{u}) (i : ι) :
    (ofSchemes X).Covers (X i) := by
  intro x
  let k := (X i).residueField x
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k)))
  let a : (ofSchemes X).ι := ⟨i, x⟩
  refine ⟨⟨a, g ≫ (X i).fromSpecResidueField x⟩, ?_⟩
  exact Scheme.fromSpecResidueField_apply x (g ((ofSchemes X).pt a))

/-- Every geometric point lifts through an étale map at any prescribed point of the fibre. -/
theorem exists_lift_at (f : X ⟶ Y) [Etale f] {i : P.ι} (y : P.spec i ⟶ Y)
    (x : X) (h : f x = y (P.pt i)) :
    ∃ t : P.spec i ⟶ X, t ≫ f = y ∧ t (P.pt i) = x := by
  have e : P.pt i = default := Subsingleton.elim _ _
  rw [e] at h ⊢
  exact Scheme.exists_fac_of_etale_of_isSepClosed f y x h

/-- Étale schemes over a scheme seen by the test family are seen by the same family. -/
theorem Covers.of_etale (h : P.Covers Y) (f : X ⟶ Y) [Etale f] : P.Covers X := by
  intro x
  obtain ⟨⟨i, y⟩, hy⟩ := h (f x)
  obtain ⟨t, _, ht⟩ := exists_lift_at f y x hy.symm
  exact ⟨⟨i, t⟩, ht⟩

/-- A surjective étale map is surjective on the points of any test family. -/
theorem map_surjective (P : PointFamily.{u}) (f : X ⟶ Y) [Etale f] [Surjective f] :
    Function.Surjective (P.map f) := by
  rintro ⟨i, y⟩
  obtain ⟨x, hx⟩ := f.surjective (y (P.pt i))
  obtain ⟨t, ht, _⟩ := exists_lift_at f y x hx
  exact ⟨⟨i, t⟩, congrArg (Sigma.mk i) ht⟩

/-- The surjectivity test for a sufficient family. -/
theorem Covers.surjective_of_map (h : P.Covers Y) (f : X ⟶ Y)
    (hf : Function.Surjective (P.map f)) : Surjective f := by
  constructor
  intro y
  obtain ⟨t, rfl⟩ := h y
  obtain ⟨s, rfl⟩ := hf t
  exact ⟨P.image s, rfl⟩

/-- A sufficient family of points detects étale covers. -/
theorem Covers.surjective_iff (h : P.Covers Y) (f : X ⟶ Y) [Etale f] :
    Surjective f ↔ Function.Surjective (P.map f) :=
  ⟨fun _ => P.map_surjective f, h.surjective_of_map f⟩

/-- A sufficient family gives a conservative family of points of the small étale site. -/
theorem Covers.isConservative (h : P.Covers X) :
    ObjectProperty.IsConservativeFamilyOfPoints
      (.ofObj (fun t : P.Point X => Scheme.pointSmallEtale t.2)) :=
  Scheme.isConservative_pointSmallEtale (fun t : P.Point X => t.2) (by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨t, rfl⟩ := h x
    exact Set.mem_iUnion.mpr ⟨t, P.pt t.1, rfl⟩)

end EtaleHomotopy.PointFamily
