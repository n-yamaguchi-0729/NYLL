/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Power
public import StacksFrontier.AlgebraicGeometry.Spaces.Immersions
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.RationalMapDomainOfDefinition
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenComplement

/-!
# Configuration spaces of separated algebraic spaces

Each forbidden coincidence is the inverse image of a relative diagonal.
Its open complement requires distinctness after restriction to every
nonempty test scheme. Finite intersections then give an open subspace.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ G) {ι : Type}
  {T : (BigFppfOver B S hS)ᵒᵖ}

/-- The closed locus of coincidence of a pair of labels when p is separated. -/
def coincidence (i j : ι) : Subfunctor (power p ι) :=
  Space.eqSubfunctor B S hS p (eval p i) (eval p j) ((eval_over p i).trans (eval_over p j).symm)

theorem mem_coincidence (t : Tuple p ι T) (i j : ι) :
    t ∈ (coincidence p i j).obj T ↔ t.coord i = t.coord j := by
  let d := pullback.diagonal p
  let l := pullback.lift (eval p i) (eval p j) ((eval_over p i).trans (eval_over p j).symm)
  let a := pullback.fst p p
  let b := pullback.snd p p
  have da (x : F.obj T) : a.app T (d.app T x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.diagonal_fst p) T) x
  have db (x : F.obj T) : b.app T (d.app T x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.diagonal_snd p) T) x
  have la : a.app T (l.app T t) = t.coord i :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (eval p i) (eval p j)
      ((eval_over p i).trans (eval_over p j).symm)) T) t
  have lb : b.app T (l.app T t) = t.coord j :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (eval p i) (eval p j)
      ((eval_over p i).trans (eval_over p j).symm)) T) t
  change (∃ x, d.app T x = l.app T t) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    exact la.symm.trans ((congrArg (a.app T) hx.symm).trans ((da x).trans
      ((db x).symm.trans ((congrArg (b.app T) hx).trans lb))))
  · intro h
    refine ⟨t.coord i, ?_⟩
    have hp : IsPullback (a.app T) (b.app T) (p.app T) (p.app T) :=
      (IsPullback.of_hasPullback p p).map ((evaluation _ (Type u)).obj T)
    exact ((Types.isPullback_iff _ _ _ _).mp hp).2.1 _ _
      ⟨(da _).trans la.symm, (db _).trans (h.trans lb.symm)⟩

/-- Avoid the collision even after arbitrary further base change. -/
def apart (i j : ι) : Subfunctor (power p ι) :=
  Space.openComplement B S hS (coincidence p i j)

theorem mem_apart (t : Tuple p ι T) (i j : ι) :
    t ∈ (apart p i j).obj T ↔
      ∀ (W : (BigFppfOver B S hS)ᵒᵖ) (g : T ⟶ W),
        F.map g (t.coord i) = F.map g (t.coord j) → IsEmpty W.unop.left.obj := by
  constructor
  · intro h W g he
    exact h W g ((mem_coincidence p ((power p ι).map g t) i j).mpr he)
  · intro h W g he
    exact h W g ((mem_coincidence p ((power p ι).map g t) i j).mp he)

/-- Impose the indicated set of inequalities. -/
def avoid (A : Set (ι × ι)) : Subfunctor (power p ι) where
  obj T := {t | ∀ a ∈ A, t ∈ (apart p a.1 a.2).obj T}
  map g _ ht a ha := (apart p a.1 a.2).map g (ht a ha)

/-- Configurations exclude collisions between every pair of distinct labels. -/
def configuration (ι : Type) : Subfunctor (power p ι) :=
  avoid p {a | a.1 ≠ a.2}

theorem mem_configuration (t : Tuple p ι T) :
    t ∈ (configuration p ι).obj T ↔
      ∀ i j, i ≠ j → ∀ (W : (BigFppfOver B S hS)ᵒᵖ) (g : T ⟶ W),
        F.map g (t.coord i) = F.map g (t.coord j) → IsEmpty W.unop.left.obj := by
  constructor
  · intro h i j hij
    exact (mem_apart p t i j).mp (h (i, j) hij)
  · intro h a ha
    exact (mem_apart p t a.1 a.2).mpr (h _ _ ha)

variable (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
  (hp : Space.IsSeparated B S hS p)

include hF hG hp

/-- Finitely many inequalities on a finite relative power define an open subspace. -/
theorem avoid_open [Finite ι] (A : Set (ι × ι)) :
    Space.IsOpenSubspace B S hS (avoid p A) := by
  have hP := power_algebraic p hF hG ι
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty =>
    have he : avoid p (∅ : Set (ι × ι)) = ⊤ := by
      apply top_unique
      intro T t _ a ha
      exact (Set.notMem_empty a ha).elim
    rw [he]
    exact Space.isOpenSubspace_top hP
  | @insert a A _ _ ih =>
    have he : avoid p (insert a A) = apart p a.1 a.2 ⊓ avoid p A := by
      ext T t
      constructor
      · intro h
        exact ⟨h a (Set.mem_insert a A), fun b hb => h b (Set.mem_insert_of_mem a hb)⟩
      · rintro ⟨ha, h⟩ b (rfl | hb)
        · exact ha
        · exact h b hb
    rw [he]
    apply Space.isOpenSubspace_inf B S hS hP _ _ _ ih
    exact Space.isOpenSubspace_openComplement B S hS hP _
      (Space.isClosedSubspace_eqSubfunctor B S hS hG hP hF p _ _ _ hp)

/-- The desired algebraic space is open in the relative power. -/
theorem configuration_open (ι : Type) [Finite ι] :
    Space.IsOpenSubspace B S hS (configuration p ι) :=
  avoid_open p hF hG hp _

end Nyll.ModuliOfCurves.Spaces
