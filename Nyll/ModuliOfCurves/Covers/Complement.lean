/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Limits
public import Nyll.ModuliOfCurves.Covers.Colimits
public import StacksFrontier.AlgebraicGeometry.Descent.OpenImmersionEtaleDescent
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ScalarExtensionSplitting
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink

/-!
# Complementary subcovers

A monomorphism of covers splits off a clopen subscheme on every test.
The square of a map of covers is cartesian, so these complements form
a cover too. Checking the coproduct on tests proves the direct-summand
axiom for the pre-Galois category.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {X Y : Cover r} (i : X ⟶ Y)
  {d e : D}

theorem hom_isPullback (f : d ⟶ e) :
    IsPullback (X.total.map f) (i.map.app d) (i.map.app e) (Y.total.map f) := by
  refine IsPullback.of_bot ?_ (i.map.naturality f) (Y.cartesian f)
  rw [i.over, i.over]
  exact X.cartesian f

variable [Mono i]

theorem clopenImmersion (a : D) : IsOpenImmersion (i.map.app a) ∧
    IsClosedImmersion (i.map.app a) :=
  (FiniteEtale.mono_iff (r.obj a) _ _ ((evaluation r a).map i)).mp
    ((evaluation r a).map_mono i)

namespace Complement

theorem openImage (a : D) : IsOpenImmersion (i.map.app a) := (clopenImmersion i a).1
theorem closedImage (a : D) : IsClosedImmersion (i.map.app a) := (clopenImmersion i a).2

attribute [local instance] openImage closedImage

/-- The open complement of the image of the subcover on one test. -/
def part (a : D) : (Y.total.obj a).Opens :=
  Stacks.WeilCohomology.rangeComplement (i.map.app a)

theorem preimage (f : d ⟶ e) : Y.total.map f ⁻¹ᵁ part i e = part i d := by
  apply TopologicalSpace.Opens.ext
  change (Y.total.map f) ⁻¹' (Set.range (i.map.app e))ᶜ = (Set.range (i.map.app d))ᶜ
  exact congrArg (·ᶜ) (AlgebraicGeometry.range_snd_of_isPullback (hom_isPullback i f)).symm

theorem finite (a : D) : IsFiniteEtale (part i a).ι := by
  let : IsClosedImmersion (part i a).ι :=
    IsClosedImmersion.of_isPreimmersion (part i a).ι (by
      rw [Scheme.Opens.range_ι]
      exact (IsOpenImmersion.isOpen_range (i.map.app a)).isClosed_compl)
  exact IsFiniteEtale.of_stacks ⟨inferInstance, inferInstance⟩

/-- The restricted map between complementary opens. -/
def arrow (f : d ⟶ e) : (part i d).toScheme ⟶ (part i e).toScheme :=
  (Y.total.map f).resLE _ _ (preimage i f).ge

theorem square (f : d ⟶ e) :
    arrow i f ≫ (part i e).ι = (part i d).ι ≫ Y.total.map f :=
  Scheme.Hom.resLE_comp_ι _ _

theorem cartesian (f : d ⟶ e) :
    IsPullback (arrow i f) (part i d).ι (part i e).ι (Y.total.map f) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (square i f).symm ?_
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, preimage]

/-- The open and closed complementary cover. -/
def cover : Cover r where
  total :=
    { obj := fun a => (part i a).toScheme
      map := fun f => arrow i f
      map_id := by
        intro a
        apply (cancel_mono (part i a).ι).mp
        rw [square, Y.total.map_id, Category.comp_id, Category.id_comp]
      map_comp := by
        intro a b c f g
        apply (cancel_mono (part i c).ι).mp
        rw [square, Y.total.map_comp, Category.assoc, square, ← Category.assoc (arrow i f),
          square, Category.assoc] }
  proj :=
    { app := fun a => (part i a).ι ≫ Y.proj.app a
      naturality := by
        intro a b f
        change arrow i f ≫ ((part i b).ι ≫ Y.proj.app b) = _
        rw [← Category.assoc, square, Category.assoc, Y.proj.naturality, Category.assoc] }
  cartesian f := (cartesian i f).paste_vert (Y.cartesian f)
  finiteEtale a := by
    change IsFiniteEtale ((part i a).ι ≫ Y.proj.app a)
    let : IsFiniteEtale (part i a).ι := finite i a
    let : IsFiniteEtale (Y.proj.app a) := Y.finiteEtale a
    infer_instance

/-- The map of the complement into the target of the original monomorphism. -/
def inclusion : cover i ⟶ Y :=
  ⟨⟨fun a => (part i a).ι, fun {_ _} f => square i f⟩, fun _ => rfl⟩

/-- A subcover and its complement form a coproduct diagram on each test. -/
def isColimitAt (a : D) :
    IsColimit (BinaryCofan.mk ((evaluation r a).map i) ((evaluation r a).map (inclusion i))) := by
  apply isColimitOfReflectsOfMapIsColimit (FiniteEtale.forget (r.obj a))
  apply isColimitOfReflectsOfMapIsColimit (Over.forget (r.obj a))
  change IsColimit (BinaryCofan.mk (i.map.app a) (part i a).ι)
  exact (Stacks.WeilCohomology.nonempty_isColimit_rangeComplement (i.map.app a)).some

/-- A subcover and its complement form a coproduct diagram in covers. -/
def isColimit : IsColimit (BinaryCofan.mk i (inclusion i)) := by
  refine isColimitOfEvaluation _ (fun a => ?_)
  exact (isColimitMapCoconeBinaryCofanEquiv (evaluation r a) i (inclusion i)).symm (isColimitAt i a)

end Complement

instance : PreGaloisCategory (Cover r) where
  hasQuotientsByFiniteGroups := by
    intro G _ _
    let : Fintype (Shrink.{0} G) := Fintype.ofFinite _
    exact hasColimitsOfShape_of_equivalence
      (Shrink.mulEquiv : Shrink.{0} G ≃* G).toSingleObjEquiv
  monoInducesIsoOnDirectSummand k _ :=
    ⟨Complement.cover k, Complement.inclusion k, ⟨Complement.isColimit k⟩⟩

end Nyll.ModuliOfCurves.Cover
