/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.PathTransport

/-!
# Compatibility of transport with composition of squares

The coherence maps are proved on the actual geometric fibers. In
particular we account for the identifications of the target point in a
composite and in a constant change of test.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

section Points

variable {U V W : Scheme.{u}} {Ω : Type u} [Field Ω]
  {A : FiniteEtale U} {B : FiniteEtale V} {C : FiniteEtale W}
  {x : Spec (.of Ω) ⟶ U} {y : Spec (.of Ω) ⟶ V} {z z' : Spec (.of Ω) ⟶ W}
  {a : A.left ⟶ B.left} {b : B.left ⟶ C.left}

private theorem send_id {x' : Spec (.of Ω) ⟶ U} {i : A.left ⟶ A.left}
    (h : Respects (A := A) (B := A) x x' i) (e : i = 𝟙 _) (p : x = x') :
    send h = eqToHom (congrArg (fun ξ => (FiniteEtale.fiber ξ).obj A) p) := by
  subst i x'
  exact (send_map (𝟙 A) h).symm.trans ((FiniteEtale.fiber x).map_id A)

private theorem send_two {c : A.left ⟶ C.left}
    (h : Respects (A := A) (B := B) x y a) (k : Respects (A := B) (B := C) y z b)
    (l : Respects (A := A) (B := C) x z' c) (e : a ≫ b = c) (p : z = z') :
    send l = send h ≫ send k ≫ eqToHom (congrArg (fun ξ => (FiniteEtale.fiber ξ).obj C) p) := by
  subst c z'
  rw [eqToHom_refl, Category.comp_id]
  exact (send_comp h k l).symm

theorem respects_map {A' : FiniteEtale U} (φ : A ⟶ A') (x : Spec (.of Ω) ⟶ U) :
    Respects (A := A) (B := A') x x φ.hom.left := by
  exact (Category.assoc (pullback.fst A.hom x) φ.hom.left A'.hom).trans
    ((congrArg (pullback.fst A.hom x ≫ ·) (MorphismProperty.Over.w φ)).trans
      pullback.condition)

end Points

namespace Transport

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω] (T : Transport r P Ω)
  {d e i : D} {A : FiniteEtale (r.obj d)} {B : FiniteEtale (r.obj e)}
  {C : FiniteEtale (r.obj i)}

theorem cross_id {a : A.left ⟶ A.left} (h : a ≫ A.hom = A.hom ≫ r.map (𝟙 d))
    (p : a = 𝟙 _) :
    T.cross (𝟙 d) (A := A) (B := A) a h = eqToHom (by rw [P.map_id]; rfl) := by
  apply NatTrans.ext
  funext x
  rw [eqToHom_app]
  have he : x = (P.map (𝟙 d)).toFunctor.obj x := by rw [P.map_id]; rfl
  exact send_id (respects_of_square (A := A) (B := A) h (T.over _ x)) p
    (congrArg (T.point d) he)

theorem cross_comp (f : d ⟶ e) (g : e ⟶ i)
    {a : A.left ⟶ B.left} {b : B.left ⟶ C.left} {c : A.left ⟶ C.left}
    (h : a ≫ B.hom = A.hom ≫ r.map f) (k : b ≫ C.hom = B.hom ≫ r.map g)
    (l : c ≫ C.hom = A.hom ≫ r.map (f ≫ g)) (p : a ≫ b = c) :
    T.cross (f ≫ g) (A := A) (B := C) c l =
      T.cross f (A := A) (B := B) a h ≫
        Functor.whiskerLeft (P.map f).toFunctor (T.cross g (A := B) (B := C) b k) ≫
        eqToHom (by rw [P.map_comp]; rfl) := by
  apply NatTrans.ext
  funext x
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
  let y := (P.map f).toFunctor.obj x
  have he : (P.map g).toFunctor.obj y = (P.map (f ≫ g)).toFunctor.obj x := by
    rw [P.map_comp]
    rfl
  exact send_two (respects_of_square (A := A) (B := B) h (T.over f x))
    (respects_of_square (A := B) (B := C) k (T.over g y))
    (respects_of_square (A := A) (B := C) l (T.over (f ≫ g) x)) p (congrArg (T.point i) he)

variable (f : d ⟶ e) {a : A.left ⟶ B.left} (h : a ≫ B.hom = A.hom ≫ r.map f)

theorem cross_pre {A' : FiniteEtale (r.obj d)} (j : A' ⟶ A)
    (p : j.hom.left ≫ a ≫ B.hom = A'.hom ≫ r.map f) :
    (T.realize d).map j ≫ T.cross f (A := A) (B := B) a h =
      T.cross f (A := A') (B := B) (j.hom.left ≫ a) ((Category.assoc _ _ _).trans p) := by
  apply NatTrans.ext
  funext x
  rw [NatTrans.comp_app]
  change (FiniteEtale.fiber (T.point d x)).map j ≫ _ = _
  let H := respects_map j (T.point d x)
  exact (congrArg (· ≫ (T.cross f (A := A) (B := B) a h).app x) (send_map j H)).trans
    (send_comp H (respects_of_square (A := A) (B := B) h (T.over f x))
      (respects_of_square (A := A') (B := B)
        ((Category.assoc j.hom.left a B.hom).trans p) (T.over f x)))

theorem cross_post {B' : FiniteEtale (r.obj e)} (j : B ⟶ B')
    (p : (a ≫ j.hom.left) ≫ B'.hom = A.hom ≫ r.map f) :
    T.cross f (A := A) (B := B) a h ≫
        Functor.whiskerLeft (P.map f).toFunctor ((T.realize e).map j) =
      T.cross f (A := A) (B := B') (a ≫ j.hom.left) p := by
  apply NatTrans.ext
  funext x
  let y := (P.map f).toFunctor.obj x
  rw [NatTrans.comp_app]
  change _ ≫ (FiniteEtale.fiber (T.point e y)).map j = _
  let H := respects_map j (T.point e y)
  exact (congrArg ((T.cross f (A := A) (B := B) a h).app x ≫ ·) (send_map j H)).trans
    (send_comp (respects_of_square (A := A) (B := B) h (T.over f x)) H
      (respects_of_square (A := A) (B := B') p (T.over f x)))

end Transport

end Nyll.ModuliOfCurves.Comparison
