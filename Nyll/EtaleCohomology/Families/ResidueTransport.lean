/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.DirectImageBaseChange
public import Nyll.EtaleCohomology.Families.FiniteFieldComparison
public import Nyll.EtaleCohomology.Families.FibreFrobenius
public import Nyll.EtaleCohomology.Families.FrobeniusSite

/-!
# Transport to a fibre over a finite field

Proper base change and a path give a comparison over the point. In
particular, the inverse arithmetic Frobenius in the fundamental group
acts by geometric Frobenius pullback on the cohomology of the fibre.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.ConstantSheaf Stacks.EtaleCohomology Stacks.Frobenius EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard subsingleton_point_group

variable {Ω k : Type u} [Field Ω] [IsSepClosed Ω] [Field k]
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] [IsSepClosure k K]
    (B : BigEtaleSite.{u}) {Y : B.Scheme} [ConnectedSpace Y.obj]
    (hk : B.Contains (Spec (.of k))) (f : (⟨Spec (.of k), hk⟩ : B.Scheme) ⟶ Y)
    {X T : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (D : Over (Spec (.of k))) [IsProper D.hom] [Smooth D.hom]
    (π : D.left ⟶ X) (s : IsPullback π D.hom g f.hom)
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b)
    (t : finiteEtaleFiberFunctor (y.map b) ≅
      finiteEtaleFiberFunctor ((fieldGeometricPoint K).map f.hom))
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (hℓ' : IsUnit (ℓ : Γ(D.left, ⊤)))
    (i : ℕ)

/-- The finite-level transport along the path and through proper base change. -/
def residueTransport (r : ℕ) :
    finiteLevelCohomology T ℓ r i ≃+ finiteLevelCohomology (fieldBaseChange D K) ℓ r i :=
  (monodromyEquiv B Y hΩ b y g h e sq hℓ i r).trans
    ((imageTransport B f (y.map b) (fieldGeometricPoint K) t g D.hom π s hℓ hℓ' i r).trans
      (finiteFieldEquiv K B hk D hℓ' i r))

private theorem residueTransport_apply (r : ℕ) (v : finiteLevelCohomology T ℓ r i) :
    residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i r v =
      finiteFieldEquiv K B hk D hℓ' i r
        (imageTransport B f (y.map b) (fieldGeometricPoint K) t g D.hom π s hℓ hℓ' i r
          (monodromyEquiv B Y hΩ b y g h e sq hℓ i r v)) := by
  let a := monodromyEquiv B Y hΩ b y g h e sq hℓ i r
  let d := imageTransport B f (y.map b) (fieldGeometricPoint K) t g D.hom π s hℓ hℓ' i r
  let c := finiteFieldEquiv K B hk D hℓ' i r
  exact (AddEquiv.trans_apply a (d.trans c) v).trans (AddEquiv.trans_apply d c (a v))

/-- All the finite comparisons arise from a single map of inverse systems. -/
theorem residueTransport_reduction (r : ℕ) (v : finiteLevelCohomology T ℓ (r + 1) i) :
    residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i r
      (finiteLevelReduction T ℓ r i v) =
    finiteLevelReduction (fieldBaseChange D K) ℓ r i
      (residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i (r + 1) v) := by
  rw [residueTransport_apply,
    monodromyEquiv_map B Y hΩ b y g h e sq hℓ i (imageReduction g ℓ i r)
      (finiteLevelReduction T ℓ r i) (levelFibreEquiv_reduction b g h e sq ℓ i r),
    imageTransport_reduction]
  exact finiteFieldEquiv_reduction K B hk D hℓ' i r _

/-- The restricted action at the point is the Galois action by pullback. -/
theorem residueTransport_action (σ : K ≃ₐ[k] K) (r : ℕ)
    (v : finiteLevelCohomology T ℓ r i) :
    residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i r
      (finiteMonodromy B Y hΩ b y g h e sq hℓ i r
        (etaleFundamentalGroupBasePointHom t
          (etaleFundamentalGroupMap f.hom (fieldGeometricPoint K)
            (galoisEquivEtaleFundamentalGroup k K K σ))) v) =
    finiteLevelCohomologyPullback ℓ (galoisBaseChange D K σ) r i
      (residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i r v) := by
  unfold finiteMonodromy
  rw [residueTransport_apply, fibreAction_apply, residueTransport_apply]
  let z := monodromyEquiv B Y hΩ b y g h e sq hℓ i r v
  have hc := imageTransport_action B f (y.map b) (fieldGeometricPoint K) t g D.hom π s hℓ hℓ' i r
    (galoisEquivEtaleFundamentalGroup k K K σ) z
  have he := finiteFieldEquiv_action K B hk D hℓ' i σ r
    (imageTransport B f (y.map b) (fieldGeometricPoint K) t g D.hom π s hℓ hℓ' i r z)
  exact (congrArg (finiteFieldEquiv K B hk D hℓ' i r) hc).trans he

include s hℓ' in
private theorem rationalMonodromy_of_galois (σ : K ≃ₐ[k] K)
    (u : fieldBaseChange D K ⟶ fieldBaseChange D K)
    (hu : ∀ r z, finiteLevelCohomologyPullback ℓ (galoisBaseChange D K σ) r i z =
      finiteLevelCohomologyPullback ℓ u r i z) :
    ∃ L : rationalEllAdicCohomology ℓ T i ≃ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ (fieldBaseChange D K) i,
      ∀ v, L (rationalMonodromy B Y hΩ b y g h e sq hℓ i
        (etaleFundamentalGroupBasePointHom t
          (etaleFundamentalGroupMap f.hom (fieldGeometricPoint K)
            (galoisEquivEtaleFundamentalGroup k K K σ))) v) =
        rationalEllAdicCohomologyPullback ℓ u i
          (L v) := by
  have hx (r : ℕ) (z : finiteLevelCohomology T ℓ r i) :=
    (residueTransport_action K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i σ r z).trans
      (hu r (residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i r z))
  have hQ := residueTransport_reduction K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i
  have hl := rationalFibreEquiv_pullback (T := T) (T' := fieldBaseChange D K) (ℓ := ℓ) (i := i)
    (residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i) hQ
    (G := EtaleFundamentalGroup Y.obj (y.map b))
    (finiteMonodromy B Y hΩ b y g h e sq hℓ i)
    (finiteMonodromy_reduction B Y hΩ b y g h e sq hℓ i)
    (etaleFundamentalGroupBasePointHom t
      (etaleFundamentalGroupMap f.hom (fieldGeometricPoint K)
        (galoisEquivEtaleFundamentalGroup k K K σ)))
    u hx
  exact ⟨rationalFibreEquiv (residueTransport K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i) hQ, hl⟩

include s hℓ' in
/-- Comparison for inverse arithmetic Frobenius on the rational representations. -/
theorem rationalMonodromy_frobenius [Fintype k] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q) :
    ∃ L : rationalEllAdicCohomology ℓ T i ≃ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ (fieldBaseChange D K) i,
      ∀ v, L (rationalMonodromy B Y hΩ b y g h e sq hℓ i
        (etaleFundamentalGroupBasePointHom t
          (etaleFundamentalGroupMap f.hom (fieldGeometricPoint K)
            (galoisEquivEtaleFundamentalGroup k K K
              (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm))) v) =
        rationalEllAdicCohomologyPullback ℓ (geometricFrobeniusBaseChange D K p q hcard) i
          (L v) := by
  exact rationalMonodromy_of_galois K B hk f g D π s hΩ b y h e sq t hℓ hℓ' i
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm (geometricFrobeniusBaseChange D K p q hcard)
    (fun r => finiteLevel_galois_eq_geometricFrobenius K D p q hcard ℓ r i)

end EtaleCohomology.Families
