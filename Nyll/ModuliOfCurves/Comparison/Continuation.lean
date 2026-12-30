/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.EtaleCovering
public import Nyll.ModuliOfCurves.Comparison.FiberSquare
public import Nyll.ModuliOfCurves.Comparison.CoveringSquare
public import Nyll.ModuliOfCurves.Comparison.Squares

/-!
# Continuation of geometric points along continuous paths

Transport along a path is conjugate to lifting the path in the finite
topological covering. Naturality holds for a map of total spaces over
any map between the underlying charts.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Point

variable {k : Type u} [NormedField k] [ProperSpace k] [IsAlgClosed k]
  {X Y : Scheme.{u}} {r : X ⟶ Spec (.of k)} {s : Y ⟶ Spec (.of k)}
  [IsAffine X] [LocallyConnectedSpace X] [IsAffine Y] [LocallyConnectedSpace Y]

variable (A : FiniteEtale X) {x y z : Point r}

/-- The bijection on one finite geometric fiber obtained by continuation. -/
def move (γ : Path.Homotopic.Quotient x y) :
    (FiniteEtale.fiber x.val).obj A ≅ (FiniteEtale.fiber y.val).obj A :=
  FintypeCat.equivEquivIso ((geometricFiber A x).symm.trans
    ((Equiv.ofBijective _ ((covering r A).monodromy_bijective γ)).trans (geometricFiber A y)))

theorem move_apply (γ : Path.Homotopic.Quotient x y) (v : Above A x) :
    (move A γ).hom (geometricFiber A x v) =
      geometricFiber A y ((covering r A).monodromy γ v) :=
  congrArg (fun w => geometricFiber A y ((covering r A).monodromy γ w))
    ((geometricFiber A x).symm_apply_apply v)

theorem move_refl (x : Point r) : move A (.refl x) = Iso.refl _ := by
  apply Iso.ext
  apply FintypeCat.hom_ext
  intro v
  obtain ⟨w, rfl⟩ := (geometricFiber A x).surjective v
  rw [move_apply, (covering r A).monodromy_refl]
  rfl

theorem move_trans (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    move A (γ.trans δ) = move A γ ≪≫ move A δ := by
  apply Iso.ext
  apply FintypeCat.hom_ext
  intro v
  obtain ⟨w, rfl⟩ := (geometricFiber A x).surjective v
  erw [Iso.trans_hom, FintypeCat.comp_apply, move_apply A _ w, move_apply A γ w,
    move_apply A δ ((covering r A).monodromy γ w),
    (covering r A).monodromy_trans_apply]

variable {A} {B : FiniteEtale Y}

private theorem rectangle {I J L M : Type*} {U V W Z : FintypeCat.{u}}
    (e : I ≃ U) (d : J ≃ V) (e' : L ≃ W) (d' : M ≃ Z)
    (p : I → J) (q : L → M) (l : I → L) (h : J → M)
    (a : U ⟶ V) (b : W ⟶ Z) (c : U ⟶ W) (z : V ⟶ Z)
    (ha : ∀ i, a (e i) = d (p i)) (hb : ∀ i, b (e' i) = d' (q i))
    (hc : ∀ i, c (e i) = e' (l i)) (hz : ∀ i, z (d i) = d' (h i))
    (hp : ∀ i, h (p i) = q (l i)) : a ≫ z = c ≫ b := by
  apply FintypeCat.hom_ext
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [FintypeCat.comp_apply, FintypeCat.comp_apply, ha, hz, hc, hb, hp]

/-- The map on the total spaces need not be a pullback. -/
theorem move_square (f : C(Point r, Point s))
    (g : C(Point (A.hom ≫ r), Point (B.hom ≫ s)))
    (hg : ∀ v, project s B (g v) = f (project r A v))
    {a : A.left ⟶ B.left} (ha : ∀ v : Point (A.hom ≫ r), v.val ≫ a = (g v).val)
    (hx : Respects (A := A) (B := B) x.val (f x).val a)
    (hy : Respects (A := A) (B := B) y.val (f y).val a)
    (γ : Path.Homotopic.Quotient x y) :
    (move A γ).hom ≫ send hy = send hx ≫ (move B (γ.map f)).hom :=
  rectangle (geometricFiber A x) (geometricFiber A y)
    (geometricFiber B (f x)) (geometricFiber B (f y))
    ((covering r A).monodromy γ) ((covering s B).monodromy (γ.map f))
    (CoveringSquare.atPoint f g hg x) (CoveringSquare.atPoint f g hg y)
    (move A γ).hom (move B (γ.map f)).hom (send hx) (send hy)
    (move_apply A γ) (move_apply B (γ.map f))
    (fun w => geometricFiber_natural (A := A) (B := B) w
      (CoveringSquare.atPoint f g hg x w) (ha w.val) hx)
    (fun w => geometricFiber_natural (A := A) (B := B) w
      (CoveringSquare.atPoint f g hg y w) (ha w.val) hy)
    (CoveringSquare.natural f g hg (covering r A) (covering s B) γ)

/-- Continuation is natural with respect to morphisms of finite étale schemes. -/
def continuation (γ : Path.Homotopic.Quotient x y) :
    FiniteEtale.fiber x.val ≅ FiniteEtale.fiber y.val :=
  NatIso.ofComponents (fun A => move A γ) (by
    intro A B a
    let b := a.hom.left
    have h : b ≫ B.hom = A.hom := MorphismProperty.Over.w a
    have e : b ≫ B.hom ≫ r = A.hom ≫ r := by rw [← Category.assoc, h]
    let f := ContinuousMap.id (Point r)
    let g : C(Point (A.hom ≫ r), Point (B.hom ≫ r)) := ⟨push b e, continuous_push _ _⟩
    have hg : ∀ v, project r B (g v) = f (project r A v) :=
      fun v => Point.ext ((Category.assoc v.val b B.hom).trans (congrArg (v.val ≫ ·) h))
    have hγ : γ.map f = γ := by obtain ⟨γ⟩ := γ; rfl
    have E := move_square (A := A) (B := B) f g hg (a := b) (fun _ => rfl)
      (respects_map a x.val) (respects_map a y.val) γ
    rw [hγ] at E
    rw [send_map a (respects_map a x.val), send_map a (respects_map a y.val)]
    exact E.symm)

end Point

end Nyll.ModuliOfCurves.Comparison
