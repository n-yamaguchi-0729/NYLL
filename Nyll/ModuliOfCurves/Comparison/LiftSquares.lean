/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Gluing

/-!
# Lifting a transition of local systems to a pullback square

Full faithfulness is only needed on the source test. An isomorphism
between two local systems along a change of test gives a unique upper
map of schemes, and this upper map makes the square cartesian.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω]

namespace Transport

open Cover.BaseChange

variable (T : Transport r P Ω) {d e : D} (f : d ⟶ e)
  {A : FiniteEtale (r.obj d)} {B : FiniteEtale (r.obj e)}

theorem fst_over :
    (pullback.fst B.hom (r.map f)) ≫ B.hom =
      ((FiniteEtale.pullback (r.map f)).obj B).hom ≫ r.map f :=
  pullback.condition

/-- The comparison isomorphism on the canonical pullback. -/
def canonical (B : FiniteEtale (r.obj e)) :
    (T.realize d).obj ((FiniteEtale.pullback (r.map f)).obj B) ≅
      (P.map f).toFunctor ⋙ (T.realize e).obj B := by
  let a := pullback.fst B.hom (r.map f)
  have := T.cross_iso f (A := (FiniteEtale.pullback (r.map f)).obj B) (B := B)
    a (fst_over f) (IsPullback.of_hasPullback B.hom (r.map f))
  exact asIso (T.cross f (A := (FiniteEtale.pullback (r.map f)).obj B) (B := B) a (fst_over f))

theorem cross_top (k : A ⟶ (FiniteEtale.pullback (r.map f)).obj B) :
    T.cross f (A := A) (B := B) (top (r.map f) k) (top_over (r.map f) k) =
      (T.realize d).map k ≫ (T.canonical f B).hom := by
  have h : k.hom.left ≫ pullback.fst B.hom (r.map f) ≫ B.hom = A.hom ≫ r.map f :=
    (Category.assoc _ _ _).symm.trans (top_over (r.map f) k)
  exact (T.cross_pre f (A := (FiniteEtale.pullback (r.map f)).obj B) (B := B)
    (fst_over f) k h).symm

theorem cross_factor {a : A.left ⟶ B.left} (h : a ≫ B.hom = A.hom ≫ r.map f) :
    T.cross f (A := A) (B := B) a h =
      (T.realize d).map (lift (A := A) (B := B) (r.map f) a h) ≫ (T.canonical f B).hom := by
  have e := T.cross_top f (A := A) (B := B) (lift (A := A) (B := B) (r.map f) a h)
  exact (T.cross_congr f (A := A) (B := B) h _
    (top_lift (A := A) (B := B) (r.map f) a h).symm).trans e

variable [(T.realize d).Faithful]

theorem cross_injective {a b : A.left ⟶ B.left}
    (h : a ≫ B.hom = A.hom ≫ r.map f) (k : b ≫ B.hom = A.hom ≫ r.map f)
    (e : T.cross f (A := A) (B := B) a h = T.cross f (A := A) (B := B) b k) : a = b := by
  rw [T.cross_factor f (A := A) (B := B) h, T.cross_factor f (A := A) (B := B) k] at e
  have eq := (T.realize d).map_injective ((cancel_mono (T.canonical f B).hom).mp e)
  exact (top_lift (A := A) (B := B) (r.map f) a h).symm.trans
    ((congrArg (top (A := A) (B := B) (r.map f)) eq).trans (top_lift (r.map f) b k))

variable [(T.realize d).Full]

theorem exists_cartesian
    (i : (T.realize d).obj A ≅ (P.map f).toFunctor ⋙ (T.realize e).obj B) :
    ∃ (a : A.left ⟶ B.left) (h : a ≫ B.hom = A.hom ≫ r.map f),
      IsPullback a A.hom B.hom (r.map f) ∧ T.cross f (A := A) (B := B) a h = i.hom := by
  let J := Functor.FullyFaithful.ofFullyFaithful (T.realize d)
  let k := J.preimageIso (i ≪≫ (T.canonical f B).symm)
  refine ⟨top (r.map f) k.hom, top_over (r.map f) k.hom, top_isPullback _ k, ?_⟩
  rw [T.cross_top f (A := A) (B := B) k.hom]
  have h : (T.realize d).map k.hom = i.hom ≫ (T.canonical f B).inv :=
    J.map_preimage (i.hom ≫ (T.canonical f B).inv)
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Transport

end Nyll.ModuliOfCurves.Comparison
