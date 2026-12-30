/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.Basic
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition
public import Nyll.SchemeTheory.RingTheory.NormIdentities
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnMapEqOneAddEpsMulSmul

/-! The trace formula for transitions of the norm. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover MonoidalCategory

noncomputable section

/-- A norm on a pair of split charts can be computed in the universal dual-number
tensor product. The two maps out of the tensor factors determine the comparison. -/
private theorem norm_on_charts
    {P Q E F : Type u} [CommRing P] [CommRing Q] [CommRing E] [CommRing F]
    [Algebra P Q] [Algebra E F] [Module.Free P Q] [Module.Finite P Q]
    {i : P →+* E} {j : Q →+* F} {r : E →+* P} {s : F →+* Q} {d : E} {e : F}
    (H : InfinitesimalChart i r d) (K : InfinitesimalChart j s e)
    (comm : ∀ p, algebraMap E F (i p) = j (algebraMap P Q p)) (eps : algebraMap E F d = e)
    (g : Q) : Algebra.norm E (1 + e * j g) = 1 + d * i (Algebra.trace P Q g) := by
  let : Algebra P E := i.toAlgebra
  let : Algebra P F := (j.comp (algebraMap P Q)).toAlgebra
  let a : DualNumber P →ₐ[P] E := DualNumber.lift
    ⟨(Algebra.ofId P E, d), H.square, fun _ => Commute.all _ _⟩
  have av (x : DualNumber P) : a x = i x.fst + d * i x.snd :=
    congrArg (i x.fst + ·) (mul_comm _ _)
  have bij : Function.Bijective a := by
    have eq : (a : DualNumber P → E) =
        (fun y : P × P => i y.1 + d * i y.2) ∘ dualPair P := funext av
    rw [eq]
    exact H.unique.comp (dualPair P).bijective
  let α := RingEquiv.ofBijective a.toRingHom bij
  let b : DualNumber P →ₐ[P] F := DualNumber.lift
    ⟨(Algebra.ofId P F, e), K.square, fun _ => Commute.all _ _⟩
  have be : b DualNumber.eps = e := DualNumber.lift_apply_eps _
  let l : Q →ₐ[P] F := { j with commutes' := fun _ => rfl }
  let f := Algebra.TensorProduct.lift b l (fun _ _ => Commute.all _ _)
  have formula (x : DualNumber P) (y : Q) : f (x ⊗ₜ[P] y) = b x * j y :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have eval (x : Q × Q) :
      f ((1 : DualNumber P) ⊗ₜ[P] x.1 + (DualNumber.eps : DualNumber P) ⊗ₜ[P] x.2) =
        j x.1 + e * j x.2 := by
    rw [map_add, formula, formula, map_one, one_mul, be]
  let q := dualTensorCoordinates P Q
  have coeff (x : Q × Q) : f (q.symm x) = j x.1 + e * j x.2 := by
    refine Eq.trans (congrArg f (q.injective ?_)) (eval x)
    simp only [q, LinearEquiv.apply_symm_apply, map_add, dualTensorCoordinates_tmul,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, DualNumber.fst_eps, DualNumber.snd_eps,
      one_smul, zero_smul, Prod.mk_add_mk, add_zero, zero_add]
  have onto : Function.Bijective f := by
    have eq : (f : DualNumber P ⊗[P] Q → F) =
        (fun y : Q × Q => j y.1 + e * j y.2) ∘ q := by
      funext x
      exact (congrArg f (q.symm_apply_apply x)).symm.trans (coeff (q x))
    rw [eq]
    exact K.unique.comp q.bijective
  let β : (DualNumber P ⊗[P] Q) ≃+* F := RingEquiv.ofBijective f.toRingHom onto
  have compat : (algebraMap E F).comp α.toRingHom =
      (β : (DualNumber P ⊗[P] Q) ≃+* F).toRingHom.comp
        (algebraMap (DualNumber P) (DualNumber P ⊗[P] Q)) := by
    refine RingHom.ext fun x => ?_
    change algebraMap E F (a x) = f (x ⊗ₜ[P] (1 : Q))
    rw [av, map_add, map_mul, comm, comm, eps, formula, map_one, mul_one, mul_comm e]; rfl
  have norm := Algebra.norm_eq_of_equiv_equiv α β compat
    ((1 : DualNumber P ⊗[P] Q) + (DualNumber.eps : DualNumber P) ⊗ₜ[P] g)
  have val : β ((DualNumber.eps : DualNumber P) ⊗ₜ[P] g) = e * j g := by
    exact (formula _ _).trans (congrArg (· * j g) be)
  rw [Algebra.norm_one_add_eps_tmul, map_add β, map_one β, val] at norm
  rw [← (congrArg α norm).trans (α.apply_symm_apply _), map_add, map_one]
  change 1 + a (TrivSqZeroExt.inr _) = _
  rw [av, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add]

/-- Rewrite the two chart opens before applying the norm-frame theorem. -/
private theorem norm_preimages
    {X Y : Scheme.{u}} (π : Y ⟶ X) (d : ℕ) (𝒰 : X.TwoAffineOpenCover) (W0 W1 : Y.Opens)
    (hW0 : W0 = π ⁻¹ᵁ 𝒰.U0) (hW1 : W1 = π ⁻¹ᵁ 𝒰.U1)
    (e₀ : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), 𝒰.U0))
    (he₀ : ∀ (W : X.Opens) (hW : W ≤ 𝒰.U0),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), W),
        ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE hW).op
          (e₀ i))
    (e₁ : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), 𝒰.U1))
    (he₁ : ∀ (W : X.Opens) (hW : W ≤ 𝒰.U1),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), W),
        ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE hW).op
          (e₁ i))
    (L : Y.Modules) (s₀ : Γ(L, W0)) (s₁ : Γ(L, W1))
    (hs₀ : Scheme.Modules.IsFrameOn s₀ W0) (hs₁ : Scheme.Modules.IsFrameOn s₁ W1)
    (T : Γ(Y, W0 ⊓ W1))
    (hs : L.presheaf.map (homOfLE inf_le_right).op s₁ = T • L.presheaf.map (homOfLE inf_le_left).op
      s₀)
    (h : W0 ⊓ W1 ≤ π ⁻¹ᵁ (𝒰.U0 ⊓ 𝒰.U1)) :
    let _ : Algebra Γ(X, 𝒰.U0 ⊓ 𝒰.U1) Γ(Y, W0 ⊓ W1) := (π.appLE (𝒰.U0 ⊓ 𝒰.U1) (W0 ⊓ W1)
      h).hom.toAlgebra
    ∃ (Ω₀ : Γ(Scheme.Modules.normModule π d L, 𝒰.U0)) (Ω₁ : Γ(Scheme.Modules.normModule π d L,
      𝒰.U1)),
      Scheme.Modules.IsFrameOn Ω₀ 𝒰.U0 ∧ Scheme.Modules.IsFrameOn Ω₁ 𝒰.U1 ∧
      (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_right).op Ω₁ =
        Algebra.norm Γ(X, 𝒰.U0 ⊓ 𝒰.U1) T • (Scheme.Modules.normModule π d L).presheaf.map (homOfLE
          inf_le_left).op Ω₀ := by
  subst W0
  subst W1
  have e : π.appLE (𝒰.U0 ⊓ 𝒰.U1) _ h = π.app (𝒰.U0 ⊓ 𝒰.U1) :=
    (π.app_eq_appLE (U := 𝒰.U0 ⊓ 𝒰.U1)).symm
  rw [e]
  exact Scheme.Modules.exists_isFrameOn_normModule_map_eq_norm_smul_of_isFrameOn_preimage
    π d 𝒰 e₀ he₀ e₁ he₁ L s₀ s₁ hs₀ hs₁ T hs

theorem exists_isFrameOn_normModule_and_map_eq_oneAddEpsMul_trace_smul
    {R : Type u} [CommRing R] {C C' : Scheme.{u}} (c : C ⟶ Spec (.of R)) (c' : C' ⟶ Spec (.of R))
    (A : Type u) [CommRing A] [Algebra R A] (𝒱 : C.TwoAffineOpenCover) (𝒲 : C'.TwoAffineOpenCover)
    (f : HomOver (RingHom.id A) (𝒱.pullback c A) (pullback.snd c (specMap R A))
      (𝒲.pullback c' A) (pullback.snd c' (specMap R A)))
    (fε : HomOver (RingHom.id (DualNumber A))
      (𝒱.pullback c (DualNumber A)) (pullback.snd c (specMap R (DualNumber A)))
      (𝒲.pullback c' (DualNumber A)) (pullback.snd c' (specMap R (DualNumber A))))
    (hsq : IsPullback fε.hom (dualNumberThickening A 𝒲 c').hom (dualNumberThickening A 𝒱 c).hom
      f.hom)
    (hW0ε : (𝒲.pullback c' (DualNumber A)).U0 = fε.hom ⁻¹ᵁ (𝒱.pullback c (DualNumber A)).U0)
    (hW1ε : (𝒲.pullback c' (DualNumber A)).U1 = fε.hom ⁻¹ᵁ (𝒱.pullback c (DualNumber A)).U1)
    [IsFinite fε.hom] [Flat fε.hom] [LocallyOfFinitePresentation fε.hom]
    (d : ℕ)
    (e₀ : Fin d → Γ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _), (𝒱.pullback c (DualNumber
      A)).U0))
    (he₀ : ∀ (W : (Limits.pullback c (specMap R (DualNumber A))).Opens) (hW : W ≤ (𝒱.pullback c
      (DualNumber A)).U0),
      ∃ b : Module.Basis (Fin d) Γ(Limits.pullback c (specMap R (DualNumber A)), W)
          Γ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _), W),
        ∀ i, b i = ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _)).presheaf.map (homOfLE hW).op
          (e₀ i))
    (e₁ : Fin d → Γ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _), (𝒱.pullback c (DualNumber
      A)).U1))
    (he₁ : ∀ (W : (Limits.pullback c (specMap R (DualNumber A))).Opens) (hW : W ≤ (𝒱.pullback c
      (DualNumber A)).U1),
      ∃ b : Module.Basis (Fin d) Γ(Limits.pullback c (specMap R (DualNumber A)), W)
          Γ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _), W),
        ∀ i, b i = ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _)).presheaf.map (homOfLE hW).op
          (e₁ i))
    (L : (Limits.pullback c' (specMap R (DualNumber A))).Modules)
    (s₀ : Γ(L, (𝒲.pullback c' (DualNumber A)).U0)) (s₁ : Γ(L, (𝒲.pullback c' (DualNumber A)).U1))
    (hs₀ : Scheme.Modules.IsFrameOn s₀ (𝒲.pullback c' (DualNumber A)).U0)
    (hs₁ : Scheme.Modules.IsFrameOn s₁ (𝒲.pullback c' (DualNumber A)).U1)
    (g : ((𝒲.pullback c' A).cover (pullback.snd c' (specMap R A))).A01)
    (hs : L.presheaf.map (homOfLE inf_le_right).op s₁ =
      (show Γ(Limits.pullback c' (specMap R (DualNumber A)),
          (𝒲.pullback c' (DualNumber A)).U0 ⊓ (𝒲.pullback c' (DualNumber A)).U1)
        from oneAddEpsMul A 𝒲 c' g) • L.presheaf.map (homOfLE inf_le_left).op s₀) :
    let _ : Algebra ((𝒱.pullback c A).cover (pullback.snd c (specMap R A))).A01
        ((𝒲.pullback c' A).cover (pullback.snd c' (specMap R A))).A01 :=
      (f.hom.appLE ((𝒱.pullback c A).U0 ⊓ (𝒱.pullback c A).U1) ((𝒲.pullback c' A).U0 ⊓ (𝒲.pullback
        c' A).U1)
        f.inf_le).hom.toAlgebra
    ∀ [Module.Free ((𝒱.pullback c A).cover (pullback.snd c (specMap R A))).A01
        ((𝒲.pullback c' A).cover (pullback.snd c' (specMap R A))).A01]
      [Module.Finite ((𝒱.pullback c A).cover (pullback.snd c (specMap R A))).A01
        ((𝒲.pullback c' A).cover (pullback.snd c' (specMap R A))).A01],
    ∃ (Ω₀ : Γ(Scheme.Modules.normModule fε.hom d L, (𝒱.pullback c (DualNumber A)).U0))
      (Ω₁ : Γ(Scheme.Modules.normModule fε.hom d L, (𝒱.pullback c (DualNumber A)).U1)),
      Scheme.Modules.IsFrameOn Ω₀ (𝒱.pullback c (DualNumber A)).U0 ∧
      Scheme.Modules.IsFrameOn Ω₁ (𝒱.pullback c (DualNumber A)).U1 ∧
      (Scheme.Modules.normModule fε.hom d L).presheaf.map (homOfLE inf_le_right).op Ω₁ =
        (show Γ(Limits.pullback c (specMap R (DualNumber A)),
            (𝒱.pullback c (DualNumber A)).U0 ⊓ (𝒱.pullback c (DualNumber A)).U1)
          from oneAddEpsMul A 𝒱 c
            (Algebra.trace ((𝒱.pullback c A).cover (pullback.snd c (specMap R A))).A01
              ((𝒲.pullback c' A).cover (pullback.snd c' (specMap R A))).A01 g)) •
        (Scheme.Modules.normModule fε.hom d L).presheaf.map (homOfLE inf_le_left).op Ω₀ := by
  intro alg free finite
  let V := 𝒱.pullback c (DualNumber A)
  let W := 𝒲.pullback c' (DualNumber A)
  let : Algebra (deformationCharts (DualNumber A) 𝒱 c).A01
      (deformationCharts (DualNumber A) 𝒲 c').A01 :=
    (fε.hom.appLE _ _ fε.inf_le).hom.toAlgebra
  obtain ⟨a, b, ha, hb, eq⟩ := norm_preimages fε.hom d V W.U0 W.U1
    hW0ε hW1ε e₀ he₀ e₁ he₁ L s₀ s₁ hs₀ hs₁ _ hs fε.inf_le
  refine ⟨a, b, ha, hb, ?_⟩
  rw [eq]
  congr 1
  refine norm_on_charts (infinitesimal_charts c A 𝒱).2.2
    (infinitesimal_charts c' A 𝒲).2.2 ?_ ?_ g
  · intro x
    let i := dualNumberThickening A 𝒱 c
    let j := dualNumberThickening A 𝒲 c'
    have comm := (fε.hom.appLE_comp_appLE i.hom _ _ _ i.inf_le fε.inf_le).trans
      ((Scheme.Hom.appLE_congr_hom hsq.w _ _ _ _).trans
        (j.hom.appLE_comp_appLE f.hom _ _ _ f.inf_le j.inf_le).symm)
    exact ConcreteCategory.congr_hom comm x
  · exact fε.appLE_algebraMap fε.inf_le DualNumber.eps

end

end AlgebraicGeometry.RelPicard
