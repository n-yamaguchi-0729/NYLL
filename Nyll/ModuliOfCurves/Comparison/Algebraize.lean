/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.FullyFaithful
public import Nyll.ModuliOfCurves.Comparison.ChangeCharts

/-!
# Effectivity of the local comparison on a diagram

Choose an algebraic model on each chart. Conjugating the transitions by
the chosen identifications and lifting the resulting isomorphisms gives
actual scheme maps. Uniqueness proves the identity and composition laws
for this family of schemes.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω]

namespace Transport

open Diagram

variable (T : Transport r P Ω) [∀ d, (T.realize d).IsEquivalence] (L : Systems P)

/-- Algebraic model of the restriction to one test scheme. -/
def model (d : D) : FiniteEtale (r.obj d) :=
  (T.realize d).objPreimage (chart L.obj d)

/-- Identifications of the algebraized local systems with the given ones. -/
def identify (d : D) : (T.realize d).obj (T.model L d) ≅ chart L.obj d :=
  (T.realize d).objObjPreimageIso _

variable {d e i : D}

theorem compatible_lift (f : d ⟶ e) :
    ∃ (a : (T.model L d).left ⟶ (T.model L e).left)
      (h : a ≫ (T.model L e).hom = (T.model L d).hom ≫ r.map f),
      IsPullback a (T.model L d).hom (T.model L e).hom (r.map f) ∧
        T.cross f (A := T.model L d) (B := T.model L e) a h =
          (relabel L (T.identify L) f).hom :=
  T.exists_cartesian f (A := T.model L d) (B := T.model L e) (relabel L (T.identify L) f)

/-- The unique morphism of local models above this change of test. -/
def arrow (f : d ⟶ e) : (T.model L d).left ⟶ (T.model L e).left :=
  (T.compatible_lift L f).choose

theorem arrow_over (f : d ⟶ e) :
    T.arrow L f ≫ (T.model L e).hom = (T.model L d).hom ≫ r.map f :=
  (T.compatible_lift L f).choose_spec.choose

theorem arrow_cartesian (f : d ⟶ e) :
    IsPullback (T.arrow L f) (T.model L d).hom (T.model L e).hom (r.map f) :=
  (T.compatible_lift L f).choose_spec.choose_spec.1

theorem arrow_cross (f : d ⟶ e) :
    T.cross f (A := T.model L d) (B := T.model L e) (T.arrow L f) (T.arrow_over L f) =
      (relabel L (T.identify L) f).hom :=
  (T.compatible_lift L f).choose_spec.choose_spec.2

theorem arrow_id (d : D) : T.arrow L (𝟙 d) = 𝟙 _ := by
  have h : 𝟙 _ ≫ (T.model L d).hom = (T.model L d).hom ≫ r.map (𝟙 d) := by
    rw [r.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine T.cross_injective (𝟙 d) (A := T.model L d) (B := T.model L d)
    (T.arrow_over L _) h ?_
  exact (T.arrow_cross L _).trans ((relabel_id L (T.identify L) d).trans
    (T.cross_id (A := T.model L d) h rfl).symm)

theorem arrow_comp (f : d ⟶ e) (g : e ⟶ i) :
    T.arrow L (f ≫ g) = T.arrow L f ≫ T.arrow L g := by
  have h : (T.arrow L f ≫ T.arrow L g) ≫ (T.model L i).hom =
      (T.model L d).hom ≫ r.map (f ≫ g) := by
    rw [Category.assoc, T.arrow_over L g, ← Category.assoc, T.arrow_over L f,
      Category.assoc, r.map_comp]
  refine T.cross_injective (f ≫ g) (A := T.model L d) (B := T.model L i)
    (T.arrow_over L _) h ?_
  rw [T.arrow_cross, relabel_comp,
    T.cross_comp f g (A := T.model L d) (B := T.model L e) (C := T.model L i)
      (T.arrow_over L f) (T.arrow_over L g) h rfl, T.arrow_cross, T.arrow_cross]

/-- The effective algebraic cover over the entire diagram of tests. -/
def algebraize : Cover r where
  total :=
    { obj := fun d => (T.model L d).left
      map := T.arrow L
      map_id := T.arrow_id L
      map_comp := T.arrow_comp L }
  proj :=
    { app := fun d => (T.model L d).hom
      naturality := fun _ _ f => T.arrow_over L f }
  cartesian := T.arrow_cartesian L
  finiteEtale d := (T.model L d).prop

end Transport

end Nyll.ModuliOfCurves.Comparison
