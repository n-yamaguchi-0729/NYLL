/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.MarkedFamily
public import Nyll.ModuliOfCurves.Stacks.DualNumberSpace
public import Nyll.ModuliOfCurves.Stacks.SliceRestriction

/-!
# Infinitesimal stabilizers as vector fields with zeros

Noninjectivity of reduction on the isomorphism presheaf gives an actual
nontrivial vertical arrow on the marked family. Apply the scheme
calculation to its total presheaf.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Stacks.Curves
  Markings Infinitesimal

universe u v w

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B integerBase hZ}
  (F : Family r) {n : ℕ}

private theorem lift_base {P : El (F.markings (Fin n)) ⥤ BigFppfOver B integerBase hZ}
    (e : Markings.forget (F.markings (Fin n)) ⋙ r = P)
    {A V : BigFppfOver B integerBase hZ} (g : A ⟶ V)
    {x y : El (F.markings (Fin n))} (a : x ⟶ y) [h : P.IsHomLift g a] :
    r.IsHomLift g a.base := by
  subst P
  let Q := Markings.forget (F.markings (Fin n)) ⋙ r
  exact IsHomLift.of_commsq r g a.base (IsHomLift.domain_eq Q g a) (IsHomLift.codomain_eq Q g a)
    (IsHomLift.commSq Q g a).w

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (hX : B.Contains X) (hk : B.Contains (Spec (.of k)))
  (hD : B.Contains (Spec (dual (.of k))))

/-- A failure of injectivity on automorphisms at a geometric point produces a
nonzero vector field fixing the marked points of its scheme model. -/
theorem exists_zeros_of_noninjective
    {P : El (F.markings (Fin n)) ⥤ BigFppfOver B integerBase hZ} [P.IsFibered]
    (e : Markings.forget (F.markings (Fin n)) ⋙ r = P)
    (x : P.Fiber (integerSiteObject B hZ hk))
    (hx : r.obj x.val.base = integerSiteObject B hZ hk)
    (α : F.total.obj x.val.base ≅ yoneda.obj (integerSiteObject B hZ hX))
    (hα : α.hom ≫ yoneda.map (integerSiteMap B hZ hX hk p) =
      F.proj.app x.val.base ≫ yoneda.map (eqToHom hx))
    (hfaith : ∀ {E : El (F.markings (Fin n))} (f : E ⟶ E),
      r.map f.base = 𝟙 _ → F.total.map f.base = 𝟙 _ → f = 𝟙 E)
    (hne : ¬ Function.Injective (((Over.iteratedSliceBackward (integerSiteObject B hZ hk)).op ⋙
      P.isomPresheaf x x).map (reduction hk hD).op)) :
    ∃ V : SheafDerivationOf p, V ≠ 0 ∧ ∃ t : Fin n → X, Function.Injective t ∧
      ∀ i, ∃ h : IsClosed ({t i} : Set X), V.Fixes (t i) h := by
  let U := integerSiteObject B hZ hk
  let V := integerSiteObject B hZ hD
  let d : V ⟶ U := integerSiteMap B hZ hD hk (dualNumberToBase k)
  let z : U ⟶ V := integerSiteMap B hZ hk hD (zeroSection (.of k))
  have hz : z ≫ d = 𝟙 U := by
    apply (BigFppfOver.toScheme B integerBase hZ).map_injective
    exact zeroSection_toBase (.of k)
  let a : Over.mk (𝟙 U) ⟶ Over.mk d := Over.homMk z hz
  by_contra h
  apply hne
  refine injective_on_slice_of_vertical P x a ?_
  intro E Y q hQ j hJ f hF hred
  have hq := F.lift_base e d q (h := hQ)
  have hj := F.lift_base e z j (h := hJ)
  have hf := F.lift_base e (𝟙 V) f (h := hF)
  have hb : r.map f.base = 𝟙 _ := by
    exact (IsHomLift.fac' r (𝟙 V) f.base).trans
      (by rw [Category.id_comp, eqToHom_trans, eqToHom_refl])
  apply hfaith f hb
  by_contra hf'
  exact h (F.exists_zeros_of_marked_vertical p hX hk hD hx α hα q j f hb hred hf')

end Nyll.ModuliOfCurves.Spaces.Family
