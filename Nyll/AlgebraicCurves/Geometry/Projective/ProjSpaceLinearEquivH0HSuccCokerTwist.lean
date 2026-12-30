/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafCechComparison
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Choose

/-! # Cokernel of multiplication by a linear form

On a standard frame, dehomogenization is a ring map and sends the principal
ideal to the ideal of the local equation. The two restriction maps therefore
give a quotient equivalence on every affine intersection. Assemble these
equivalences by the cochain comparison for kernels and cohomology quotients.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_refl rO_rO)

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.ProjSpace.HomogeneousChartSections

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicCurves.Geometry.Projective
namespace Proofs.ProjSpace_exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup.P2mQuotSec

variable {n : ℕ} {k : Type u} [CommRing k] {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))
    (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)

/-- Local value of the equation in a coordinate frame. -/
def tℓ (i : Fin (n + 1)) : Γ(Z, pullbackChart φ i) :=
  pullAway φ i (frac 1 ⟨ℓ, hℓ⟩ i)

theorem tℓ_cocycle (i j : Fin (n + 1)) :
    rO (inf_le_left : pullbackChart φ i ⊓ pullbackChart φ j ≤ pullbackChart φ i)
        (tℓ φ ℓ hℓ i) =
      rO inf_le_left (frameUnit φ i j) ^ 1 * rO inf_le_right (tℓ φ ℓ hℓ j) := by
  have inc := (pullbackOverlap_eq_inf φ i j).ge
  simpa only [map_mul, map_pow, rO_rO, tℓ] using
    congrArg (rO inc) (restrictFun_pullAway_frac φ 1 ⟨ℓ, hℓ⟩ i j)

end Proofs.ProjSpace_exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup.P2mQuotSec
end AlgebraicCurves.Geometry.Projective

namespace AlgebraicGeometry.ProjSpace

open AlgebraicCurves.Geometry.Projective.Proofs
open ProjSpace_exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup.P2mQuotSec (tℓ)

namespace HyperplaneRestriction

variable {n : ℕ} {k : Type} [CommRing k] {Z Y : Scheme.{0}}

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) k
local notation "S" => MvPolynomial (Fin (n + 1)) k

private def equation (ℓ : S) (hℓ : ℓ.IsHomogeneous 1) (i : Fin (n + 1)) :
    Γ(Proj 𝒜, standardOpen k n i) :=
  Proj.awayToSection 𝒜 (X i) (frac 1 ⟨ℓ, hℓ⟩ i)

private theorem principal (ℓ : S) (hℓ : ℓ.IsHomogeneous 1) (i : Fin (n + 1)) :
    Ideal.span {s : Γ(Proj 𝒜, standardOpen k n i) |
      ∃ (d : ℕ) (p : S) (hp : p.IsHomogeneous d),
        p ∈ Ideal.span {ℓ} ∧ s = Proj.awayToSection 𝒜 (X i) (frac d ⟨p, hp⟩ i)} =
      Ideal.span {equation ℓ hℓ i} := by
  let f : S →+* Γ(Proj 𝒜, standardOpen k n i) :=
    (Proj.awayToSection 𝒜 (X i)).hom.comp (Stacks.SymmetricAway.toChartFull i).toRingHom
  have eval (d : ℕ) (p : S) (hp : p.IsHomogeneous d) :
      f p = Proj.awayToSection 𝒜 (X i) (frac d ⟨p, hp⟩ i) :=
    by
      apply congrArg (Proj.awayToSection 𝒜 (X i)).hom
      refine (Stacks.SymmetricAway.toChartFull_eq_mkChart i d p hp).trans ?_
      apply HomogeneousLocalization.val_injective
      rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨d, p, hp, mem, rfl⟩
    have image := Ideal.mem_map_of_mem f mem
    rw [Ideal.map_span, Set.image_singleton, eval d p hp, eval 1 ℓ hℓ] at image
    exact image
  · refine Ideal.span_le.mpr ?_
    rintro _ rfl
    exact Ideal.subset_span ⟨1, ℓ, hℓ, Ideal.subset_span rfl, rfl⟩

private theorem natural (j : Y ⟶ Z) {U V : Z.Opens} (h : V ≤ U) (s : Γ(Z, U)) :
    (j.app V).hom (rO h s) =
      rO (j.preimage_mono h) ((j.app U).hom s) :=
  congrArg (fun a : Γ(Z, U) ⟶ Γ(Y, j ⁻¹ᵁ V) => a.hom s) (j.naturality (homOfLE h).op)

variable (φ : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) (j : Y ⟶ Z)

local notation "B" => (φ ≫ ProjSpace.π k n)
local notation "B'" => ((j ≫ φ) ≫ ProjSpace.π k n)

private theorem cocycle {U : Z.Opens} {i l : Fin (n + 1)}
    (hi : U ≤ pullbackChart φ i) (hl : U ≤ pullbackChart φ l) (a : Fin (n + 1)) :
    rO hi (frameUnit φ i l) * rO hl (frameUnit φ l a) =
      rO hi (frameUnit φ i a) := by
  simpa only [map_mul, rO_rO] using
    congrArg (rO ((le_inf hi hl).trans (pullbackOverlap_eq_inf φ i l).ge))
      (frameUnit_cocycle φ i l a)

private def coord {m : ℕ} {U : Z.Opens} {i : Fin (n + 1)}
    (hi : U ≤ pullbackChart φ i) (x : twistObj B φ m U) : Γ(Z, U) :=
  rO (le_inf le_rfl hi) (x.val i)

private theorem coord_bijective (m : ℕ) {U : Z.Opens} {i : Fin (n + 1)}
    (hi : U ≤ pullbackChart φ i) :
    Function.Bijective (coord φ (m := m) hi) := by
  let extend (s : Γ(Z, U)) (l : Fin (n + 1)) : Γ(Z, U ⊓ pullbackChart φ l) :=
    rO inf_le_right (frameUnit φ l i) ^ m * rO inf_le_left s
  have recover (x : twistObj B φ m U) : x.val = extend (coord φ hi x) := by
    funext l
    have inc : U ⊓ pullbackChart φ l ≤ U ⊓ pullbackChart φ l ⊓ pullbackChart φ i :=
      le_inf le_rfl (inf_le_left.trans hi)
    simpa only [coord, extend, map_mul, map_pow, rO_rO, rO_refl]
      using congrArg (rO inc) (x.compat l i)
  refine ⟨fun x y h => twistObj.ext ((recover x).trans
    ((congrArg extend h).trans (recover y).symm)), fun s => ?_⟩
  have compatible : TwistCompat φ m U (extend s) := by
    intro l a
    simp only [extend, map_pow, map_mul, rO_rO]
    rw [← mul_assoc, ← mul_pow, cocycle]
  refine ⟨⟨_, compatible⟩, ?_⟩
  change rO (le_inf le_rfl hi) (extend s i) = s
  unfold extend
  rw [frameUnit_self, map_one, one_pow, one_mul, rO_rO, rO_refl]

private def pull (m : ℕ) (U : Z.Opens) :
    twistObj B φ m U →ₗ[k] twistObj B' (j ≫ φ) m (j ⁻¹ᵁ U) where
  toFun x := ⟨fun i => (j.app (U ⊓ pullbackChart φ i)).hom (x.val i), by
    intro i l
    have eq := congrArg (j.app (U ⊓ pullbackChart φ i ⊓ pullbackChart φ l)).hom (x.compat i l)
    rw [map_mul, map_pow, natural, natural, natural] at eq
    exact eq⟩
  map_add' x y := twistObj.ext (funext fun i =>
    map_add (j.app (U ⊓ pullbackChart φ i)).hom (x.val i) (y.val i))
  map_smul' r x := by
    have base : (j.app U).hom ((Scheme.TwoAffineOpenCover.algebraOfHom B U).algebraMap r) =
        (Scheme.TwoAffineOpenCover.algebraOfHom B' (j ⁻¹ᵁ U)).algebraMap r := by
      have eq := j.sectionsRingMap_comp B (V := U) le_rfl
      rw [Scheme.Hom.appLE_eq_app] at eq
      rw [Category.assoc]
      exact congrArg (fun a : CommRingCat.of k ⟶ Γ(Y, j ⁻¹ᵁ U) => a.hom r) eq
    refine twistObj.ext (funext fun i => ?_)
    change (j.app (U ⊓ pullbackChart φ i)).hom
      (rO inf_le_left ((Scheme.TwoAffineOpenCover.algebraOfHom B U).algebraMap r) *
        x.val i) =
      rO (j.preimage_mono (inf_le_left : U ⊓ pullbackChart φ i ≤ U))
        ((Scheme.TwoAffineOpenCover.algebraOfHom B' (j ⁻¹ᵁ U)).algebraMap r) *
        (j.app (U ⊓ pullbackChart φ i)).hom (x.val i)
    rw [map_mul, natural, base]

private theorem pull_coord (m : ℕ) {U : Z.Opens} {i : Fin (n + 1)}
    (hi : U ≤ pullbackChart φ i) (x : twistObj B φ m U) :
    coord (j ≫ φ) (i := i) (j.preimage_mono hi) (pull φ j m U x) =
      (j.app U).hom (coord φ hi x) :=
  (natural j (le_inf le_rfl hi) (x.val i)).symm

private theorem pull_res (m : ℕ) {U V : Z.Opens} (h : V ≤ U) (x : twistObj B φ m U) :
    pull φ j m V (twistRes B φ m h x) =
      twistRes B' (j ≫ φ) m (j.preimage_mono h) (pull φ j m U x) :=
  twistObj.ext (funext fun i => natural j (inf_le_inf_right (pullbackChart φ i) h) (x.val i))

variable [IsClosedImmersion φ] [IsClosedImmersion j]

private theorem localKernel (ℓ : S) (hℓ : ℓ.IsHomogeneous 1)
    (L : (Proj 𝒜).IdealSheafData) (hL : ∀ i, L.ideal
      ⟨standardOpen k n i, (stdCover k n).isAffineOpen ⟨i⟩⟩ = Ideal.span {equation ℓ hℓ i})
    (ker : (j ≫ φ).ker = φ.ker ⊔ L)
    (V : (Proj 𝒜).affineOpens) (i : Fin (n + 1)) (hi : V.val ≤ standardOpen k n i) :
    RingHom.ker (j.app (φ ⁻¹ᵁ V.val)).hom =
      Ideal.span {rO (φ.preimage_mono hi) (tℓ φ ℓ hℓ i)} := by
  let f := (φ.app V.val).hom
  let g := (j.app (φ ⁻¹ᵁ V.val)).hom
  have onto : Function.Surjective f := φ.app_surjective V.val V.property
  have comp : Ideal.comap f (RingHom.ker g) = (φ.ker.ideal V) ⊔ L.ideal V := by
    change RingHom.ker ((j ≫ φ).app V.val).hom = _
    rw [← (j ≫ φ).ker_apply, ker]
    rfl
  have zero : Ideal.map f (φ.ker.ideal V) = ⊥ := by
    rw [φ.ker_apply, RingHom.ker_eq_comap_bot]
    exact Ideal.map_comap_of_surjective _ onto _
  have eq := congrArg (Ideal.map f) comp
  rw [Ideal.map_comap_of_surjective _ onto, Ideal.map_sup, zero, bot_sup_eq] at eq
  have restr := L.map_ideal (U := V)
    (V := ⟨standardOpen k n i, (stdCover k n).isAffineOpen ⟨i⟩⟩) hi
  rw [← restr, hL, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at eq
  exact eq.trans (congrArg (fun z : Γ(Z, φ ⁻¹ᵁ V.val) => Ideal.span {z})
    (natural φ hi (equation ℓ hℓ i)))

variable (d : ℕ)
local notation "F" => twist B φ (d + 1)
local notation "G" => twist B' (j ≫ φ) (d + 1)
variable (μ : OModulePresheaf.Hom (twist (φ ≫ ProjSpace.π k n) φ d)
    (twist (φ ≫ ProjSpace.π k n) φ (d + 1)))
local notation "Q" => OModulePresheaf.coker μ
local notation "K" => stdCoverPullback φ
local notation "K'" => stdCoverPullback (j ≫ φ)

omit [IsClosedImmersion φ] in
private theorem chartEquiv (ℓ : S) (hℓ : ℓ.IsHomogeneous 1)
    (law : ∀ U x i, (μ.app U x).val i =
      rO inf_le_right (tℓ φ ℓ hℓ i) * x.val i)
    {U : Z.Opens} (aff : IsAffineOpen U) {i : Fin (n + 1)} (hi : U ≤ pullbackChart φ i)
    (ker : RingHom.ker (j.app U).hom = Ideal.span {rO hi (tℓ φ ℓ hℓ i)}) :
    ∃ e : (Q).obj U ≃ₗ[k] (G).obj (j ⁻¹ᵁ U),
      ∀ x : (F).obj U, e (Submodule.Quotient.mk x) = pull φ j (d + 1) U x := by
  let p : (F).obj U →ₗ[k] (G).obj (j ⁻¹ᵁ U) := pull φ j (d + 1) U
  have inj := (coord_bijective (j ≫ φ) (d + 1) (i := i) (j.preimage_mono hi)).injective
  have surj : Function.Surjective p := by
    intro y
    obtain ⟨a, ha⟩ := j.app_surjective U aff
      (coord (j ≫ φ) (i := i) (j.preimage_mono hi) y)
    obtain ⟨x, hx⟩ := (coord_bijective φ (d + 1) hi).surjective a
    refine ⟨x, inj ?_⟩
    unfold p
    erw [pull_coord φ j (d + 1) hi, hx]
    exact ha
  have mul (x : twistObj B φ d U) :
      coord φ hi (μ.app U x) = rO hi (tℓ φ ℓ hℓ i) * coord φ hi x := by
    unfold coord
    erw [law U x i, map_mul, rO_rO]
  have image : LinearMap.range (μ.app U) = LinearMap.ker p := by
    apply Submodule.ext
    intro x
    have z : coord (j ≫ φ) (m := d + 1) (i := i) (j.preimage_mono hi) 0 = 0 := by
      unfold coord
      rw [twistObj.zero_val, Pi.zero_apply, map_zero]
    have van : x ∈ LinearMap.ker p ↔ coord φ hi x ∈ RingHom.ker (j.app U).hom := by
      erw [LinearMap.mem_ker, RingHom.mem_ker]
      exact ⟨fun h => (pull_coord φ j (d + 1) hi x).symm.trans
        ((congrArg (coord (j ≫ φ) (i := i) (j.preimage_mono hi)) h).trans
          z), fun h =>
        inj (((pull_coord φ j (d + 1) hi x).trans h).trans z.symm)⟩
    erw [van, ker, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, mul y⟩
    · rintro ⟨a, ha⟩
      obtain ⟨y, hy⟩ := (coord_bijective φ d hi).surjective a
      refine ⟨y, (coord_bijective φ (d + 1) hi).injective ?_⟩
      rw [mul, hy, ha]
  refine ⟨(Submodule.quotEquivOfEq _ _ image).trans (p.quotKerEquivOfSurjective surj), ?_⟩
  intro x
  erw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem intersection {r : ℕ} (s : (K).Idx r) :
    (K').inter s = j ⁻¹ᵁ (K).inter s := by
  change (⨅ a, (K').U (s.val a)) = j ⁻¹ᵁ (⨅ a, (K).U (s.val a))
  rw [Stacks.Cech.preimage_iInf]
  rfl

private theorem comparison (ℓ : S) (hℓ : ℓ.IsHomogeneous 1)
    (law : ∀ U x i, (μ.app U x).val i =
      rO inf_le_right (tℓ φ ℓ hℓ i) * x.val i)
    (L : (Proj 𝒜).IdealSheafData) (hL : ∀ i, L.ideal
      ⟨standardOpen k n i, (stdCover k n).isAffineOpen ⟨i⟩⟩ = Ideal.span {equation ℓ hℓ i})
    (ker : (j ≫ φ).ker = φ.ker ⊔ L)
    (r : ℕ) (s : (K).Idx r) :
    ∃ e : (Q).obj ((K).inter s) ≃ₗ[k] (G).obj ((K').inter s),
      ∀ x : (F).obj ((K).inter s), e (Submodule.Quotient.mk x) =
        (G).res (intersection φ j s).le (pull φ j (d + 1) _ x) := by
  let V : (Proj 𝒜).affineOpens :=
    ⟨(stdCover k n).inter s, Stacks.Cech.inter_isAffineOpen (ProjSpace.π k n)
      (stdCover k n).U (stdCover k n).isAffineOpen s.val⟩
  let i := (s.val 0).down
  have hi : V.val ≤ standardOpen k n i := (stdCover k n).inter_le s 0
  have base : (K).inter s = φ ⁻¹ᵁ V.val := by
    change (⨅ a, (K).U (s.val a)) = φ ⁻¹ᵁ (⨅ a, (stdCover k n).U (s.val a))
    rw [Stacks.Cech.preimage_iInf]
    rfl
  have inc : (K).inter s ≤ pullbackChart φ i := base.le.trans (φ.preimage_mono hi)
  have eq : RingHom.ker (j.app ((K).inter s)).hom =
      Ideal.span {rO inc (tℓ φ ℓ hℓ i)} := by
    generalize (K).inter s = U at base inc ⊢
    subst U
    exact localKernel φ j ℓ hℓ L hL ker V i hi
  obtain ⟨e, he⟩ := chartEquiv φ j d μ ℓ hℓ law
    (base.symm ▸ V.property.preimage φ) inc eq
  refine ⟨e.trans (restrictionAlongEquality G (intersection φ j s).symm), fun x => ?_⟩
  erw [LinearEquiv.trans_apply, he]
  rfl

private theorem assemble
    (e : ∀ r (s : (K).Idx r), (Q).obj ((K).inter s) ≃ₗ[k] (G).obj ((K').inter s))
    (he : ∀ r (s : (K).Idx r) (x : (F).obj ((K).inter s)),
      e r s (Submodule.Quotient.mk x) =
        (G).res (intersection φ j s).le (pull φ j (d + 1) _ x)) :
    ∃ E : ∀ r, (Q).cochain K r ≃ₗ[k] (G).cochain K' r,
      (∀ r x, E (r + 1) ((Q).d K r x) = (G).d K' r (E r x)) ∧
      ∀ r x s, E r x s = e r s (x s) := by
  let L := stdCoverPullback (j ≫ φ)
  let E (r : ℕ) : (Q).cochain K r ≃ₗ[k] (G).cochain L r := by
    letI : (s : (K).Idx r) → AddCommMonoid ((G).obj (L.inter s)) :=
      fun s => inferInstanceAs (AddCommMonoid ((G).obj (L.inter (show L.Idx r from s))))
    letI : (s : (K).Idx r) → Module k ((G).obj (L.inter s)) :=
      fun s => inferInstanceAs (Module k ((G).obj (L.inter (show L.Idx r from s))))
    exact LinearEquiv.piCongrRight (φ := fun s : (K).Idx r => (Q).obj ((K).inter s))
      (ψ := fun s : (K).Idx r => (G).obj (L.inter s)) (e r)
  have face (r : ℕ) (s : (K).Idx (r + 1)) (l : Fin (r + 2))
      (x : (Q).obj ((K).inter ((K).face s l))) :
      e _ s ((Q).res (CechCochains.inter_le_omit (K).U s.val l) x) =
        (G).res (CechCochains.inter_le_omit L.U s.val l) (e _ ((K).face s l) x) := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range
      (μ.app ((K).inter ((K).face s l)))) x
    let h := CechCochains.inter_le_omit (K).U s.val l
    change e _ s (Submodule.Quotient.mk (twistRes (φ ≫ ProjSpace.π k n) φ (d + 1) h y)) = _
    erw [he, he, pull_res]
    let a := pull φ j (d + 1) _ y
    exact ((G).res_res (intersection φ j s).le (j.preimage_mono h) a).trans
      ((G).res_res (CechCochains.inter_le_omit L.U s.val l)
        (intersection φ j ((K).face s l)).le a).symm
  have commute (r : ℕ) (x : (Q).cochain K r) : E (r + 1) ((Q).d K r x) = (G).d L r (E r x) := by
    funext s
    change e _ s ((Q).d K r x s) = (G).d L r (E r x) s
    erw [(Q).d_apply K r x s, (G).d_apply L r (E r x) s, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    erw [map_zsmul]
    exact congrArg (fun z : (G).obj (L.inter s) => (-1 : ℤ) ^ (l : ℕ) • z)
      (face r s l (x ((K).face s l)))
  exact ⟨E, commute, fun _ _ _ => rfl⟩

private theorem pull_value (s : (K).Idx 0) (i : Fin (n + 1))
    (x : (F).obj ((K).inter s)) (P : S) (hP : P.IsHomogeneous (d + 1))
    (hx : x.val i = rO inf_le_right (pullAway φ i (frac (d + 1) ⟨P, hP⟩ i))) :
    ((G).res (intersection φ j s).le (pull φ j (d + 1) _ x)).val i =
      rO inf_le_right (pullAway (j ≫ φ) i (frac (d + 1) ⟨P, hP⟩ i)) := by
  let h := intersection φ j s
  change rO (inf_le_inf_right (pullbackChart (j ≫ φ) i) h.le)
    ((j.app ((K).inter s ⊓ pullbackChart φ i)).hom (x.val i)) = _
  erw [hx, natural, rO_rO]
  rfl

private theorem cohomology_of_comparison
    (e : ∀ r (s : (K).Idx r), (Q).obj ((K).inter s) ≃ₗ[k] (G).obj ((K').inter s))
    (he : ∀ r (s : (K).Idx r) (x : (F).obj ((K).inter s)),
      e r s (Submodule.Quotient.mk x) =
        (G).res (intersection φ j s).le (pull φ j (d + 1) _ x)) :
    ∃ (e₀ : (Q).H0 K ≃ₗ[k] (G).H0 K')
      (_e : ∀ i : ℕ, (Q).HSucc K i ≃ₗ[k] (G).HSucc K' i),
      ∀ (c : (F).cochain K 0) (hc : c ∈ (F).H0 K)
        (P : S) (hP : P.IsHomogeneous (d + 1)),
        (∀ (s : (K).Idx 0) (i : Fin (n + 1)),
          (c s).val i = rO inf_le_right (pullAway φ i (frac (d + 1) ⟨P, hP⟩ i))) →
        ∀ (s : (K').Idx 0) (i : Fin (n + 1)),
          ((e₀ ((OModulePresheaf.imCokerSES μ).proj.toAffHom.H0Map K ⟨c, hc⟩)).val s).val i =
            rO inf_le_right (pullAway (j ≫ φ) i (frac (d + 1) ⟨P, hP⟩ i)) := by
  obtain ⟨E, commute, eval⟩ := assemble φ j d μ e he
  refine ⟨LinearEquiv.cochainKernelEquiv ((Q).d K) ((G).d K') E commute 0,
    LinearEquiv.cochainQuotientEquiv ((Q).d K) ((G).d K') E commute, ?_⟩
  intro c hc P hP values s i
  change (E 0 (fun t => Submodule.Quotient.mk (c t)) s).val i = _
  erw [eval, he]
  exact pull_value φ j d s i (c s) P hP (values s i)

end HyperplaneRestriction

open HyperplaneRestriction in
theorem exists_linearEquiv_H0_HSucc_coker_twist_of_ker_eq_sup
    (n : ℕ) (k : Type) [CommRing k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      [IsClosedImmersion ιk]
    (ℓ : MvPolynomial (Fin (n + 1)) k) (hℓ : ℓ.IsHomogeneous 1)
    (𝓘ℓ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).IdealSheafData)
    (h𝓘ℓ : ∀ i, 𝓘ℓ.ideal ⟨standardOpen k n i, (stdCover k n).isAffineOpen ⟨i⟩⟩ =
      Ideal.span {s : Γ(Proj (homogeneousSubmodule (Fin (n + 1)) k), standardOpen k n i) |
        ∃ (d : ℕ) (p : MvPolynomial (Fin (n + 1)) k) (hp : p.IsHomogeneous d),
          p ∈ Ideal.span {ℓ} ∧ s = Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) k)
            (X i) (frac d ⟨p, hp⟩ i)})
    (Z' : Scheme.{0}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      [IsClosedImmersion ι']
    (hker : ι'.ker = ιk.ker ⊔ 𝓘ℓ) (d : ℕ)
    (_htc : ∀ i j, rO (inf_le_left : pullbackChart ιk i ⊓ pullbackChart ιk j ≤ _)
        (tℓ ιk ℓ hℓ i) =
      rO inf_le_left (frameUnit ιk i j) ^ 1 * rO inf_le_right (tℓ ιk ℓ hℓ j))
    (μ : OModulePresheaf.Hom (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d)
      (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)))
    (hμ : ∀ U g i, (μ.app U g).val i =
      rO inf_le_right (tℓ ιk ℓ hℓ i) * g.val i) :
    ∃ (e₀ : (OModulePresheaf.coker μ).H0 (ProjSpace.stdCoverPullback ιk) ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).H0 (ProjSpace.stdCoverPullback ι'))
      (_e : ∀ i : ℕ, (OModulePresheaf.coker μ).HSucc (ProjSpace.stdCoverPullback ιk) i ≃ₗ[k]
        (ProjSpace.twist (ι' ≫ ProjSpace.π k n) ι' (d + 1)).HSucc (ProjSpace.stdCoverPullback ι')
          i),
      ∀ (c : (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).cochain
        (ProjSpace.stdCoverPullback ιk) 0)
        (hc : c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk (d + 1)).H0
          (ProjSpace.stdCoverPullback ιk))
        (G : MvPolynomial (Fin (n + 1)) k) (hG : G.IsHomogeneous (d + 1)),
          (∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
            (c s).val i = rO inf_le_right (pullAway ιk i (frac (d + 1) ⟨G, hG⟩ i))) →
          ∀ (s : (stdCoverPullback ι').Idx 0) (i : Fin (n + 1)),
            ((e₀ ((OModulePresheaf.imCokerSES μ).proj.toAffHom.H0Map (stdCoverPullback ιk)
              ⟨c, hc⟩)).val s).val i =
                rO inf_le_right (pullAway ι' i (frac (d + 1) ⟨G, hG⟩ i)) := by
  classical
  have sub : ιk.ker ≤ ι'.ker := le_sup_left.trans hker.ge
  obtain ⟨j, rfl⟩ : ∃ j : Z' ⟶ Zk, ι' = j ≫ ιk :=
    ⟨IsClosedImmersion.lift ιk ι' sub, (IsClosedImmersion.lift_fac _ _ _).symm⟩
  have : IsClosedImmersion j := IsClosedImmersion.of_comp_isClosedImmersion j ιk
  have principalCharts (i : Fin (n + 1)) : 𝓘ℓ.ideal
      ⟨standardOpen k n i, (stdCover k n).isAffineOpen ⟨i⟩⟩ = Ideal.span {equation ℓ hℓ i} :=
    (h𝓘ℓ i).trans (principal ℓ hℓ i)
  choose e he using comparison ιk j d μ ℓ hℓ hμ 𝓘ℓ principalCharts hker
  exact cohomology_of_comparison ιk j d μ e he

end AlgebraicGeometry.ProjSpace
