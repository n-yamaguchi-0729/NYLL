/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.Affine.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.EqAppLEMapEq

/-! # Exactness on affine strips from one fibre

Use the cokernel of the first differential directly. Its coordinates
glue to scalar sections on the first factor, regardless of whether the
given representatives are cocycles. Evaluation at a single rational
point kills these scalars, so right exactness supplies local primitives.
-/

public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u

namespace AlgebraicGeometry.OModulePresheaf
namespace StripDescent
noncomputable section

section Coordinates
variable {k A B C : Type u} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup C] [Module k C]

private def coefficient (l : Module.Dual k B) : A ⊗[k] B →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap.comp (l.lTensor A)

private theorem coeff_pure (l : Module.Dual k B) (a : A) (b : B) :
    coefficient l (a ⊗ₜ[k] b) = l b • a := by
  rw [coefficient, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul]

private theorem coeff_map (r : A →ₗ[k] C) (l : Module.Dual k B) (z : A ⊗[k] B) :
    coefficient l (TensorProduct.map r LinearMap.id z) = r (coefficient l z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [map_tmul, LinearMap.id_apply, coeff_pure, coeff_pure, map_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem detect (d : C →ₗ[k] B) (z : A ⊗[k] B)
    (hz : ∀ l : Module.Dual k B, (∀ c, l (d c) = 0) → coefficient l z = 0) :
    ∃ x, d.lTensor A x = z := by
  classical
  let q := (LinearMap.range d).mkQ
  apply (Module.Flat.lTensor_exact A (LinearMap.exact_map_mkQ_range d) z).mp
  let basis := Module.Free.chooseBasis k (B ⧸ LinearMap.range d)
  let e := (LinearEquiv.lTensor A basis.repr).trans
    (TensorProduct.finsuppScalarRight k k A _)
  apply e.injective
  rw [map_zero]
  ext i
  let l := (basis.coord i).comp q
  have formula (w : A ⊗[k] B) : e (q.lTensor A w) i = coefficient l w := by
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, add_apply, hx, hy, map_add]
    | tmul a b =>
      simp only [e, LinearMap.lTensor_tmul, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
        TensorProduct.finsuppScalarRight_apply_tmul_apply, coeff_pure]; rfl
  exact (formula z).trans (hz l (fun c => by
    have vanish : q (d c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, rfl⟩
    unfold l; rw [LinearMap.comp_apply, vanish, map_zero]))

end Coordinates

private theorem id_on {Y : Scheme.{u}} (V : Y.Opens) (h : V ≤ (𝟙 Y) ⁻¹ᵁ V) :
    ((𝟙 Y) : Y ⟶ Y).appLE V V h = 𝟙 _ := by
  erw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
  exact Y.presheaf.map_id _

private theorem appPair {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens} (h : V ≤ g ⁻¹ᵁ U) (k : W ≤ f ⁻¹ᵁ V)
    (x : Γ(Z, U)) :
    (f.appLE V W k).hom ((g.appLE U V h).hom x) =
      ((f ≫ g).appLE U W (k.trans (f.preimage_mono h))).hom x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.appLE_comp_appLE g U V W h k)) x


private theorem beforeRes {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} {W : X.Opens}
    (h : W ≤ f ⁻¹ᵁ V) (k : V ≤ U) (x : Γ(Y, U)) :
    (f.appLE V W h).hom ((Y.presheaf.map (homOfLE k).op).hom x) =
      (f.appLE U W (h.trans (f.preimage_mono k))).hom x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.map_appLE h (homOfLE k).op)) x

private theorem afterRes {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V W : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (k : W ≤ V) (x : Γ(Y, U)) :
    (X.presheaf.map (homOfLE k).op).hom ((f.appLE U V h).hom x) =
      (f.appLE U W (k.trans h)).hom x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.appLE_map h (homOfLE k).op)) x

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k)) [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (K : Y.OrderedAffineCover)

local notation "A" => unit fX
local notation "B" => unit fY
local notation "D" => unit (p₁ ≫ fX)
private abbrev rectangles (U : X.affineOpens) (n : ℕ) :=
  ∀ t : K.Idx n, (D).obj (p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ K.inter t)

include hP in
private theorem compare (U : X.affineOpens) (n : ℕ) :
    ∃ e : (A).obj U.val ⊗[k] (B).cochain K n ≃ₗ[k] rectangles fX p₁ p₂ K U n,
      ∀ (a : (A).obj U.val) (z : (B).cochain K n) (t : K.Idx n),
        e (a ⊗ₜ[k] z) t = (p₁.appLE U.val (p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ K.inter t) inf_le_left).hom a *
          (p₂.appLE (K.inter t) (p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ K.inter t) inf_le_right).hom (z t) := by
  classical
  let := Scheme.TwoAffineOpenCover.algebraOfHom fX U.val
  have comp (t : K.Idx n) :=
    (Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback
    fX fY p₁ p₂ hP U.val U.property (K.inter t)
      (Stacks.Cech.inter_isAffineOpen fY K.U K.isAffineOpen t.val)).2
  let changeRing (t : K.Idx n) :
      (A).obj U.val ⊗[k] (B).obj (K.inter t) ≃ₗ[k]
        (D).obj (p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ K.inter t) := (comp t).choose
  refine ⟨(TensorProduct.piRight k k ((A).obj U.val)
    (fun t : K.Idx n => (B).obj (K.inter t))).trans (LinearEquiv.piCongrRight changeRing),
    fun a z t => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  exact (comp t).choose_spec a (z t)

end
end StripDescent
open StripDescent

theorem exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒱 : Y.OrderedAffineCover)
    (e : ∀ (U : X.affineOpens) (σ : 𝒱.Idx 1), Γ(P, p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (_he : ∀ U : X.affineOpens, ∀ ρ : 𝒱.Idx (1 + 1),
      ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.val)
            (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U ρ.val j)))).op).hom
              (e U (𝒱.face ρ j)) = 0)
    (hcompat : ∀ (U U' : X.affineOpens) (hle : U'.val ≤ U.val),
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U'.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          ((TopologicalSpace.Opens.map p₁.base).monotone (hle)) : p₁ ⁻¹ᵁ U'.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤
            p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e U σ) - e U' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U'.val)
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (g (𝒱.face σ j)))
    (hslice : ∀ U : X.affineOpens, x₀ ⁻¹ᵁ U.val = ⊤ →
      ∃ g : ∀ i : 𝒱.Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter i)),
      ∀ σ : 𝒱.Idx (0 + 1), (iY.app (p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).hom (e U σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone
              (inf_le_inf_left (p₁ ⁻¹ᵁ U.val)
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val
                j))))).op).hom (g (𝒱.face σ j))) :
    ∀ U : X.affineOpens, ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e U σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U.val)
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (g (𝒱.face σ j)) := by
  classical
  let A := unit fX
  let B := unit fY
  let F := unit (p₁ ≫ fX)
  let D := B.d 𝒱 0
  let box (U : X.affineOpens) (V : Y.Opens) := p₁ ⁻¹ᵁ U.val ⊓ p₂ ⁻¹ᵁ V
  let sections := rectangles fX p₁ p₂ 𝒱
  choose E pure using StripDescent.compare fX fY p₁ p₂ hP 𝒱
  let delta (U : X.affineOpens) (z : sections U 0) : sections U 1 :=
    fun t => ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
      F.res (inf_le_inf_left _ (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U t.val j)))
        (z (𝒱.face t j))
  have chain (U : X.affineOpens) (x : A.obj U.val ⊗[k] B.cochain 𝒱 0) :
      E U 1 (D.lTensor _ x) = delta U (E U 0 x) := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, map_add]
      funext t
      simp only [delta, Pi.add_apply]
      erw [Finset.sum_add_distrib.symm]
      exact Finset.sum_congr rfl fun j _ => by erw [map_add, smul_add]; rfl
    | tmul a z =>
      funext t
      unfold D delta
      erw [LinearMap.lTensor_tmul, pure, d_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pure]
      unfold F B
      erw [unit_res_apply (π := fY), map_zsmul, mul_smul_comm]
      refine congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) ?_
      change _ = (P.presheaf.map (homOfLE _).op).hom (_ * _)
      erw [map_mul]
      erw [beforeRes p₂, afterRes p₁, afterRes p₂]
      rfl
  let z (U : X.affineOpens) := (E U 1).symm (e U)
  have lift (U : X.affineOpens) : E U 1 (z U) = e U := (E U 1).apply_symm_apply _
  have exactCompat (U V : X.affineOpens) (h : V.val ≤ U.val) :
      ∃ a, D.lTensor (A.obj V.val) a = TensorProduct.map (A.res h) LinearMap.id (z U) - z V := by
    obtain ⟨g, hg⟩ := hcompat U V h
    have restrict (x : A.obj U.val ⊗[k] B.cochain 𝒱 1) (t : 𝒱.Idx 1) :
        E V 1 (TensorProduct.map (A.res h) LinearMap.id x) t =
          F.res (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter t) (p₁.preimage_mono h)) (E U 1 x t) := by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      | tmul a b =>
        rw [map_tmul, LinearMap.id_apply, pure, pure]
        unfold F A
        simp only [unit_res_apply]
        erw [map_mul, beforeRes p₁, afterRes p₁, afterRes p₂]
    refine ⟨(E V 0).symm g, (E V 1).injective ?_⟩
    erw [chain, LinearEquiv.apply_symm_apply, map_sub, lift]
    funext t
    erw [Pi.sub_apply, restrict, lift]
    exact (hg t).symm
  let point : ↥(Spec (CommRingCat.of k)) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U, aff, mem, _⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X))
    (show x₀.base point ∈ (⊤ : X.Opens) from trivial)
  let O : X.affineOpens := ⟨U, aff⟩
  have full : x₀ ⁻¹ᵁ O.val = ⊤ :=
    eq_top_iff.mpr fun y _ => by rw [Subsingleton.elim y point]; exact mem
  let α := Scheme.ΓSpecIso (.of k)
  let eval := (x₀.appLE O.val ⊤ full.ge ≫ α.hom).hom
  have const (a : k) : eval ((fX.appLE ⊤ O.val le_top).hom (α.inv.hom a)) = a := by
    unfold eval
    change α.hom.hom ((x₀.appLE O.val ⊤ full.ge).hom
      ((fX.appLE ⊤ O.val le_top).hom (α.inv.hom a))) = _
    erw [appPair x₀ fX, Scheme.Hom.appLE_congr_hom hx₀ _ _ _ le_top, id_on]
    exact ConcreteCategory.congr_hom α.inv_hom_id a
  let ev : A.obj O.val →ₗ[k] k :=
    { toFun := eval
      map_add' := map_add eval
      map_smul' := fun a b => by
        let v : Γ(X, O.val) := b
        change eval ((fX.appLE ⊤ O.val le_top).hom (α.inv.hom a) * v) = a * eval v
        rw [map_mul, const] }
  have inside (V : Y.Opens) : V ≤ iY ⁻¹ᵁ box O V := by
    intro y hy
    refine ⟨?_, ?_⟩
    · change y ∈ (iY ≫ p₁) ⁻¹ᵁ O.val
      rw [hiY₁, Scheme.Hom.comp_preimage, full]
      trivial
    · change y ∈ (iY ≫ p₂) ⁻¹ᵁ V
      rw [hiY₂]
      exact hy
  let specialize := (TensorProduct.lid k (B.cochain 𝒱 1)).toLinearMap.comp
    (TensorProduct.map ev (LinearMap.id : B.cochain 𝒱 1 →ₗ[k] _))
  have action (x : A.obj O.val ⊗[k] B.cochain 𝒱 1) (t : 𝒱.Idx 1) :
      specialize x t = (iY.appLE _ _ (inside (𝒱.inter t))).hom (E O 1 x t) := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]; exact (map_add _ _ _).symm
    | tmul a b =>
      erw [pure, map_mul (iY.appLE _ _ (inside (𝒱.inter t))).hom,
        appPair iY p₁ inf_le_left (inside _),
        appPair iY p₂ inf_le_right (inside _),
        Scheme.Hom.appLE_congr_hom hiY₂ _ _ _ (show 𝒱.inter t ≤ (𝟙 Y) ⁻¹ᵁ 𝒱.inter t from le_rfl),
        id_on]
      let v : Γ(Y, 𝒱.inter t) := b t
      change (fY.appLE ⊤ (𝒱.inter t) le_top).hom (α.inv.hom (eval a)) * v = _
      have eq : α.inv.hom (eval a) = (x₀.appLE O.val ⊤ full.ge).hom a :=
        ConcreteCategory.congr_hom α.hom_inv_id _
      erw [eq, appPair fY x₀, Scheme.Hom.appLE_congr_hom hiY₁.symm]
      · rfl
  obtain ⟨g, hg⟩ := hslice O full
  let primitive : B.cochain 𝒱 0 :=
    fun t => B.res (inside (𝒱.inter t)) (g t)
  have atPoint : specialize (z O) = D primitive := by
    funext t
    erw [action, lift, Scheme.Hom.appLE, CommRingCat.comp_apply, hg, map_sum]
    unfold D
    rw [d_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_zsmul]
    exact congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
      ((B.res_res (inside (𝒱.inter t)) (iY.preimage_mono
        (inf_le_inf_left _ (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U t.val j))))
          (g (𝒱.face t j))).trans
        (B.res_res (CechCochains.inter_le_omit 𝒱.U t.val j) (inside _) _).symm)
  intro V
  have annihilates (l : Module.Dual k (B.cochain 𝒱 1)) (hl : ∀ a, l (D a) = 0) :
      coefficient l (z V) = 0 := by
    have compat (I J : X.affineOpens) (h : J.val ≤ I.val) :
        A.res h (coefficient l (z I)) = coefficient l (z J) := by
      obtain ⟨a, ha⟩ := exactCompat I J h
      have killed (x : A.obj J.val ⊗[k] B.cochain 𝒱 0) :
          coefficient l (D.lTensor _ x) = 0 := by
        induction x using TensorProduct.inductionOn with
        | tmul u v => rw [LinearMap.lTensor_tmul, coeff_pure, hl, zero_smul]
        | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      have eq := killed a
      rw [ha, map_sub, coeff_map, sub_eq_zero] at eq
      exact eq
    obtain ⟨a, ha⟩ := Scheme.exists_forall_eq_appLE_of_forall_map_eq_of_bijective fX hX
      (fun I => coefficient (A := A.obj I.val) l (z I)) compat
    have pair (x : A.obj O.val ⊗[k] B.cochain 𝒱 1) :
        ev (coefficient l x) = l (specialize x) := by
      induction x using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul u v =>
        rw [coeff_pure, map_smul]
        change l v * ev u = l (ev u • v)
        rw [map_smul, smul_eq_mul, mul_comm]
    have scalar := pair (z O)
    rw [atPoint, hl, ha O] at scalar
    have zero : a = 0 := (const a).symm.trans scalar
    exact (ha V).trans (by rw [zero, map_zero, map_zero]; rfl)
  obtain ⟨w, hw⟩ := detect D (z V) annihilates
  refine ⟨E V 0 w, fun t => ?_⟩
  exact congrFun ((lift V).symm.trans ((congrArg (E V 1) hw.symm).trans (chain V w))) t

end AlgebraicGeometry.OModulePresheaf
