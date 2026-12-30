/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.BaseChange

/-!
# Transport of a geometric fiber along a square of schemes

We use the actual NYLL fiber functor, including its choice of pullback.
Maps on fibers are functorial even when the point on the new test is
only propositionally equal to the image of the given point.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {S U V W : Scheme.{u}} {A : FiniteEtale U} {B : FiniteEtale V}
  {C : FiniteEtale W} {x : S ⟶ U} {y : S ⟶ V} {z : S ⟶ W}
  {f : U ⟶ V} {a : A.left ⟶ B.left} {b : B.left ⟶ C.left}

/-- The restriction of the given map to the fiber over `x` lands over `y`. -/
def Respects {A : FiniteEtale U} {B : FiniteEtale V} (x : S ⟶ U) (y : S ⟶ V)
    (a : A.left ⟶ B.left) : Prop :=
  (pullback.fst A.hom x ≫ a) ≫ B.hom = pullback.snd A.hom x ≫ y

theorem respects_of_square (h : a ≫ B.hom = A.hom ≫ f) (e : x ≫ f = y) :
    Respects (A := A) (B := B) x y a := by
  unfold Respects
  rw [Category.assoc, h, ← Category.assoc, pullback.condition, Category.assoc, e]

/-- Transport over a common source. -/
def transport (h : Respects (A := A) (B := B) x y a) :
    (FiniteEtale.pullback x).obj A ⟶ (FiniteEtale.pullback y).obj B :=
  MorphismProperty.Over.homMk (pullback.lift _ _ h) (pullback.lift_snd _ _ _)

theorem transport_fst (h : Respects (A := A) (B := B) x y a) :
    (transport h).hom.left ≫ pullback.fst B.hom y = pullback.fst A.hom x ≫ a :=
  pullback.lift_fst _ _ _

theorem transport_snd (h : Respects (A := A) (B := B) x y a) :
    (transport h).hom.left ≫ pullback.snd B.hom y = pullback.snd A.hom x :=
  MorphismProperty.Over.w (transport h)

private theorem eq_transport (h : Respects (A := A) (B := B) x y a)
    (φ : (FiniteEtale.pullback x).obj A ⟶ (FiniteEtale.pullback y).obj B)
    (hφ : φ.hom.left ≫ pullback.fst B.hom y = pullback.fst A.hom x ≫ a) :
    φ = transport h := by
  apply (FiniteEtale.forget S).map_injective
  apply Over.OverMorphism.ext
  exact pullback.hom_ext (hφ.trans (transport_fst h).symm)
    ((MorphismProperty.Over.w φ).trans (transport_snd h).symm)

private theorem paste {X Y Z : Scheme.{u}} (x' : X ⟶ A.left) (y' : Y ⟶ B.left)
    (z' : Z ⟶ C.left) (u : X ⟶ Y) (v : Y ⟶ Z)
    (hu : u ≫ y' = x' ≫ a) (hv : v ≫ z' = y' ≫ b) :
    (u ≫ v) ≫ z' = x' ≫ a ≫ b := by
  rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc]

theorem transport_comp (h : Respects (A := A) (B := B) x y a)
    (k : Respects (A := B) (B := C) y z b)
    (l : Respects (A := A) (B := C) x z (a ≫ b)) :
    transport h ≫ transport k = transport l := by
  apply eq_transport
  exact paste (A := A) (B := B) (C := C) (a := a) (b := b)
    (pullback.fst A.hom x) (pullback.fst B.hom y) (pullback.fst C.hom z)
    (transport h).hom.left (transport k).hom.left (transport_fst h) (transport_fst k)

theorem transport_map {A' : FiniteEtale U} (φ : A ⟶ A')
    (h : Respects (A := A) (B := A') x x φ.hom.left) :
    (FiniteEtale.pullback x).map φ = transport h :=
  eq_transport h _
    (finiteEtaleBaseChange_map_left_fst x ((FiniteEtale.equivStacks U).functor.map φ))

theorem transport_iso (h : Respects (A := A) (B := B) x y a)
    (s : IsPullback a A.hom B.hom f) (e : x ≫ f = y) : IsIso (transport h) := by
  have t := (IsPullback.of_hasPullback A.hom x).paste_horiz s
  rw [e] at t
  let i : (FiniteEtale.pullback x).obj A ≅ (FiniteEtale.pullback y).obj B :=
    MorphismProperty.Over.isoMk t.isoPullback t.isoPullback_hom_snd
  rw [← eq_transport h i.hom t.isoPullback_hom_fst]
  infer_instance

variable {Ω : Type u} [Field Ω] {ξ : Spec (.of Ω) ⟶ U} {η : Spec (.of Ω) ⟶ V}

/-- Transport on the NYLL finite sets of geometric points. -/
def send (h : Respects (A := A) (B := B) ξ η a) :
    (FiniteEtale.fiber ξ).obj A ⟶ (FiniteEtale.fiber η).obj B :=
  (FiniteEtale.forgetScheme Ω).map (transport h)

theorem send_iso (h : Respects (A := A) (B := B) ξ η a)
    (s : IsPullback a A.hom B.hom f) (e : ξ ≫ f = η) : IsIso (send h) := by
  exact @Functor.map_isIso _ _ _ _ _ _ (FiniteEtale.forgetScheme Ω) (transport h)
    (transport_iso h s e)

theorem send_comp {ζ : Spec (.of Ω) ⟶ W}
    (h : Respects (A := A) (B := B) ξ η a)
    (k : Respects (A := B) (B := C) η ζ b)
    (l : Respects (A := A) (B := C) ξ ζ (a ≫ b)) :
    send h ≫ send k = send l :=
  ((FiniteEtale.forgetScheme Ω).map_comp _ _).symm.trans
    (congrArg (FiniteEtale.forgetScheme Ω).map (transport_comp h k l))

theorem send_map {A' : FiniteEtale U} (φ : A ⟶ A')
    (h : Respects (A := A) (B := A') ξ ξ φ.hom.left) :
    (FiniteEtale.fiber ξ).map φ = send h :=
  congrArg (FiniteEtale.forgetScheme Ω).map (transport_map φ h)

end Nyll.ModuliOfCurves.Comparison
