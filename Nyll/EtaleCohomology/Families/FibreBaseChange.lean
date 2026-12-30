/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.DirectImageBaseChange
public import Nyll.EtaleCohomology.Families.LevelTransport
public import Nyll.EtaleCohomology.Families.MonodromyContinuity

/-!
# Restriction of the arithmetic representation on fibre cohomology

The finite systems comparing a proper smooth family and its base change
give a single isomorphism of rational fibre cohomology representations.
The two fibres may be taken at independent base points.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.ConstantSheaf Stacks.EtaleCohomology EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard subsingleton_point_group

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (B : BigEtaleSite.{u}) {Y Z : B.Scheme} [ConnectedSpace Y.obj] [ConnectedSpace Z.obj]
    (f : Z ⟶ Y) {X X' T T' : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (g' : X' ⟶ Z.obj) [IsProper g'] [Smooth g'] (p : X' ⟶ X) (s : IsPullback p g' g f.hom)
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b)
    (hΩ' : B.Contains (Spec (.of Ω'))) (b' : Spec (.of Ω') ⟶ Z.obj)
    (y' : GeometricPoint (Spec (.of Ω'))) (h' : T' ⟶ Spec (.of Ω')) (e' : T' ⟶ X')
    (sq' : IsPullback e' h' g' b')
    (t : finiteEtaleFiberFunctor (y.map b) ≅ finiteEtaleFiberFunctor ((y'.map b').map f.hom))
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (hℓ' : IsUnit (ℓ : Γ(X', ⊤)))
    (i : ℕ)

/-- Comparison between two fibres, first transporting along the path
and then applying proper base change at its endpoint. -/
def finiteFibreBaseChange (r : ℕ) :
    finiteLevelCohomology T ℓ r i ≃+ finiteLevelCohomology T' ℓ r i :=
  (monodromyEquiv B Y hΩ b y g h e sq hℓ i r).trans
    ((imageTransport B f (y.map b) (y'.map b') t g g' p s hℓ hℓ' i r).trans
      (monodromyEquiv B Z hΩ' b' y' g' h' e' sq' hℓ' i r).symm)

private theorem fibreBaseChange_apply (r : ℕ) (v : finiteLevelCohomology T ℓ r i) :
    monodromyEquiv B Z hΩ' b' y' g' h' e' sq' hℓ' i r
      (finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ' i r v) =
    imageTransport B f (y.map b) (y'.map b') t g g' p s hℓ hℓ' i r
      (monodromyEquiv B Y hΩ b y g h e sq hℓ i r v) := by
  unfold finiteFibreBaseChange
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- The comparison commutes with reduction, even on non-liftable classes. -/
theorem finiteFibreBaseChange_reduction (r : ℕ) (v : finiteLevelCohomology T ℓ (r + 1) i) :
    finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ' i r
        (finiteLevelReduction T ℓ r i v) =
      finiteLevelReduction T' ℓ r i
        (finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ'
          i (r + 1) v) := by
  apply (monodromyEquiv B Z hΩ' b' y' g' h' e' sq' hℓ' i r).injective
  rw [fibreBaseChange_apply,
    monodromyEquiv_map B Y hΩ b y g h e sq hℓ i (j := i) (r := r + 1) (s := r)
      (imageReduction g ℓ i r) (finiteLevelReduction T ℓ r i)
      (levelFibreEquiv_reduction b g h e sq ℓ i r),
    monodromyEquiv_map B Z hΩ' b' y' g' h' e' sq' hℓ' i (j := i) (r := r + 1) (s := r)
      (imageReduction g' ℓ i r)
      (finiteLevelReduction T' ℓ r i) (levelFibreEquiv_reduction b' g' h' e' sq' ℓ i r),
    fibreBaseChange_apply]
  exact imageTransport_reduction B f (y.map b) (y'.map b') t g g' p s hℓ hℓ' i r
    (monodromyEquiv B Y hΩ b y g h e sq hℓ i (r + 1) v)

/-- Equivariance at every finite level. -/
theorem finiteFibreBaseChange_action (γ : EtaleFundamentalGroup Z.obj (y'.map b'))
    (r : ℕ) (v : finiteLevelCohomology T ℓ r i) :
    finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ' i r
      (finiteMonodromy B Y hΩ b y g h e sq hℓ i r
        (etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMap f.hom (y'.map b') γ)) v) =
    finiteMonodromy B Z hΩ' b' y' g' h' e' sq' hℓ' i r γ
      (finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ' i r v) := by
  apply (monodromyEquiv B Z hΩ' b' y' g' h' e' sq' hℓ' i r).injective
  unfold finiteMonodromy
  rw [fibreBaseChange_apply, fibreAction_apply, fibreAction_apply, fibreBaseChange_apply]
  exact imageTransport_action B f (y.map b) (y'.map b') t g g' p s hℓ hℓ' i r γ
    (monodromyEquiv B Y hΩ b y g h e sq hℓ i r v)

include s in
/-- Geometric monodromy is isomorphic to the restriction of arithmetic
monodromy. No semisimplicity or assumptions on the cohomology groups
are needed for this comparison. -/
theorem rationalMonodromy_restriction :
    ∃ l : rationalEllAdicCohomology ℓ T' i ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ T i,
      ∀ (γ : EtaleFundamentalGroup Z.obj (y'.map b')) v,
        l (rationalMonodromy B Z hΩ' b' y' g' h' e' sq' hℓ' i γ v) =
        rationalMonodromy B Y hΩ b y g h e sq hℓ i
          (etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMap f.hom (y'.map b') γ))
          (l v) := by
  let q := finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ' i
  have hq := finiteFibreBaseChange_reduction B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t
    hℓ hℓ' i
  let L := rationalFibreEquiv q hq
  refine ⟨L.symm, fun γ v => ?_⟩
  have hγ := finiteFibreBaseChange_action B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t
    hℓ hℓ' i γ
  have hv := rationalFibreEquiv_action (T := T) (T' := T') (ℓ := ℓ) (i := i)
    (finiteFibreBaseChange B f g g' p s hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ hℓ' i) hq
    (G := EtaleFundamentalGroup Y.obj (y.map b)) (H := EtaleFundamentalGroup Z.obj (y'.map b'))
    (finiteMonodromy B Y hΩ b y g h e sq hℓ i)
    (finiteMonodromy_reduction B Y hΩ b y g h e sq hℓ i)
    (finiteMonodromy B Z hΩ' b' y' g' h' e' sq' hℓ' i)
    (finiteMonodromy_reduction B Z hΩ' b' y' g' h' e' sq' hℓ' i)
    (etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMap f.hom (y'.map b') γ)) γ
    hγ (L.symm v)
  refine L.symm_apply_eq.mpr ?_
  exact (hv.trans (congrArg (rationalMonodromy B Z hΩ' b' y' g' h' e' sq' hℓ' i γ)
    (L.apply_symm_apply v))).symm

end EtaleCohomology.Families
