/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.GaloisCategory
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorComparison

/-!
# Change of geometric point for the group of a stack

An étale path is an isomorphism of geometric fiber functors. Over a
connected base paths exist. The induced group maps are strictly natural
when the target path is the image of the source path. If the two paths
are chosen independently the discrepancy is conjugation by one element,
independent of the group element being transported.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

universe u v w v' w'

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {a b : D}
  {Ω Ω' : Type u} [Field Ω] [Field Ω']

theorem path_nonempty [TestConnected r] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ r.obj a) (z : Spec (.of Ω') ⟶ r.obj b) :
    Nonempty (fiber r a x ≅ fiber r b z) :=
  nonempty_iso_of_exact (fiber r a x) (fiber r b z)

variable (r) {E : Type w'} [Category.{v'} E] (y : E ⥤ D)
  {c d : E} {s : Spec (.of Ω) ⟶ r.obj (y.obj c)} {t : Spec (.of Ω') ⟶ r.obj (y.obj d)}
  (p : fiber (y ⋙ r) c s ≅ fiber (y ⋙ r) d t)

/-- The induced path uses the restrictions of the same covers. -/
def mapPath : fiber r (y.obj c) s ≅ fiber r (y.obj d) t :=
  Functor.isoWhiskerLeft (restrict r y) p

theorem map_path (σ : Aut (fiber (y ⋙ r) c s)) :
    continuousConjAut (mapPath r y p) (map r y c s σ) =
      map r y d t (continuousConjAut p σ) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rw [map_app]
  change _ ≫ (map r y c s σ).asIso.hom.app X ≫ _ = _
  rw [map_app]
  rfl

/-- Both choices may vary independently. The conjugating element works for every σ. -/
theorem map_path_conjugate (q : fiber r (y.obj c) s ≅ fiber r (y.obj d) t) :
    ∃ g : Aut (fiber r (y.obj d) t), ∀ σ : Aut (fiber (y ⋙ r) c s),
      continuousConjAut q (map r y c s σ) =
        MulAut.conj g (map r y d t (continuousConjAut p σ)) := by
  refine ⟨Aut.of ((mapPath r y p).symm ≪≫ q), fun σ => ?_⟩
  rw [← map_path]
  exact continuousConjAut_eq_conj (mapPath r y p) q (map r y c s σ)

end Nyll.ModuliOfCurves.Cover
