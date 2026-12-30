/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearMapHomogeneousSubmoduleTwistObjTopValEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceHomogeneousXMulPowApplyEq
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedNumeratorLifting
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistGlobalSections

/-! # Eventual polynomial generation on a closed subscheme

Keep the graded pieces represented by polynomials. These have a one-generator
presentation. Clearing a coordinate denominator identifies their Čech groups
with those of all twist sections. The augmentation theorem therefore lifts an
arbitrary section in sufficiently large degree.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO)

noncomputable section

universe u

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory MvPolynomial HomogeneousChartSections
open ProjSpaceCech ProjSpaceCech.GradedModule

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PolynomialPieces

variable {A : Type u} [CommRing A] {n : ℕ}
variable {Z : Scheme.{u}} (φ : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))

local notation "S" => MvPolynomial (Fin (n + 1)) A
local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) A
local notation "B" => (φ ≫ ProjSpace.π A n)
local notation "T" => twistGradedModule φ B

private def component (d : ℕ) : S →ₗ[A] ↥(𝒜 d) :=
  (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_isHomogeneous d p)

private def readDegree (d : ℕ) : S →ₗ[A] twistObj B φ d ⊤ :=
  (homogeneousEvaluation φ d ⊤).comp (component d)

/-- Evaluate the homogeneous pieces separately, placing no terms in negative degrees. -/
private def coefficients : S →ₗ[A] twistFam B φ where
  toFun p := fun e => if 0 ≤ e then (readDegree φ e.toNat p).val else 0
  map_add' p q := by
    funext e
    change (if 0 ≤ e then (readDegree φ e.toNat (p + q)).val else 0) =
      (if 0 ≤ e then (readDegree φ e.toNat p).val else 0) +
      (if 0 ≤ e then (readDegree φ e.toNat q).val else 0)
    split <;> simp only [map_add, twistObj.add_val, add_zero]
  map_smul' a p := by
    funext e i
    rw [RingHom.id_apply]
    erw [twistFam.smul_apply φ B]
    by_cases h : 0 ≤ e
    · simp only [ite_eq_left h, LinearMap.map_smul, twistObj.algebraMap_smul, twistObj.smul_val,
        restrictFun_algebraMap']
    · simp only [ite_eq_right h, Pi.zero_apply, mul_zero]

private theorem atDegree (d : ℕ) {p : S} (hp : p ∈ 𝒜 d) :
    coefficients φ p d = (homogeneousEvaluation φ d ⊤ ⟨p, hp⟩).val := by
  change (if 0 ≤ (d : ℤ) then (readDegree φ (d : ℤ).toNat p).val else 0) = _
  rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
  have self : component d p = ⟨p, hp⟩ := by
    apply Subtype.ext
    change homogeneousComponent d p = p
    rw [homogeneousComponent_of_mem hp, ite_eq_left rfl]
  exact congrArg (fun q => (homogeneousEvaluation φ d ⊤ q).val) self

private theorem supported {d : ℕ} {p : S} (hp : p ∈ 𝒜 d) :
    coefficients φ p ∈ (T).grade d := by
  refine ⟨fun e he => ?_, fun h => False.elim (by omega), fun _ => ?_⟩
  · change (if 0 ≤ e then (readDegree φ e.toNat p).val else 0) = 0
    split
    · have vanish : component e.toNat p = 0 := by
        apply Subtype.ext
        change homogeneousComponent e.toNat p = 0
        rw [homogeneousComponent_of_mem hp]
        split <;> first | rfl | omega
      rw [readDegree, LinearMap.comp_apply, vanish, map_zero, twistObj.zero_val]
    · rfl
  · rw [atDegree φ d hp, Int.toNat_natCast]
    exact (homogeneousEvaluation φ d ⊤ ⟨p, hp⟩).compat

private theorem degreeExt {d : ℤ} {x y : twistFam B φ}
    (hx : x ∈ (T).grade d) (hy : y ∈ (T).grade d) (eq : x d = y d) : x = y := by
  funext e
  by_cases h : e = d
  · exact h.symm ▸ eq
  exact (hx.1 e h).trans (hy.1 e h).symm

private theorem timesCoordinate (j : Fin (n + 1)) (p : S) :
    coefficients φ (X j * p) = (T).xMul j (coefficients φ p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    erw [mul_add, map_add, map_add, map_add, hp, hq]
    rfl
  | monomial a r =>
    let d := a.degree
    let q : S := monomial a r
    have hq : q ∈ 𝒜 d := (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ rfl)
    have hX : X j * q ∈ 𝒜 (d + 1) := by
      rw [Nat.add_comm d 1, MvPolynomial.mem_homogeneousSubmodule]
      exact (isHomogeneous_X A j).mul hq
    have hm := (T).xMul_mem_grade j d _ (supported φ hq)
    rw [← Nat.cast_add_one] at hm
    refine degreeExt φ (supported φ hX) hm ?_
    funext i
    change coefficients φ (X j * q) (↑(d + 1)) i =
      twistXMul φ B j (coefficients φ q) (↑(d + 1)) i
    rw [twistXMul_apply, atDegree φ _ hX, show ((d + 1 : ℕ) : ℤ) - 1 = d by omega,
      atDegree φ d hq]
    let res := rO (inf_le_right : (⊤ : Z.Opens) ⊓ pullbackChart φ i ≤ pullbackChart φ i)
    change res (pullAway φ i (frac (d + 1) ⟨X j * q, hX⟩ i)) =
      res (frameUnit φ i j) * res (pullAway φ i (frac d ⟨q, hq⟩ i))
    have law := frameUnit_pow_mul_pullAway_frac φ i j 1 d ⟨q, hq⟩
    rw [← map_mul]
    apply congrArg res
    simpa only [pow_one] using law.symm

private def graded : GradedModule.Hom (free A n) T where
  toLinearMap := coefficients φ
  xMul_comm j := LinearMap.ext (timesCoordinate φ j)
  mem_grade d p hp := by
    change p ∈ freeGrade A n d at hp
    by_cases h : 0 ≤ d
    · rw [freeGrade_of_nonneg A n h] at hp
      simpa only [Int.toNat_of_nonneg h] using! supported φ hp
    · erw [freeGrade, ite_eq_right h, Submodule.mem_bot] at hp
      erw [hp, (coefficients φ).map_zero]
      exact Submodule.zero_mem _

/-- Restrict only the graded pieces. Localized numerators always lie in a piece. -/
private abbrev pieces : GradedModule A n where
  M := (T).M
  grade d := ((free A n).grade d).map (coefficients φ)
  xMul := (T).xMul
  xMul_comm := (T).xMul_comm
  xMul_mem_grade j d x hx := by
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr
      ⟨_, (free A n).xMul_mem_grade j d p hp, timesCoordinate φ j p⟩

private def inclusion : GradedModule.Hom (pieces φ) T where
  toLinearMap := LinearMap.id
  xMul_comm _ := rfl
  mem_grade d x hx := by
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    exact (graded φ).mem_grade d p hp

private theorem finite : IsFG (pieces φ) := by
  let L : GradedModule.Hom (GradedModule.pi (fun _ : Unit => FD A n 0)) (pieces φ) :=
    { toLinearMap := (coefficients φ).comp (LinearMap.proj ())
      mem_grade := fun d f hf => by
        have h : f () ∈ (free A n).grade (d + 0) := hf () (Set.mem_univ _)
        rw [add_zero] at h
        exact Submodule.mem_map.mpr ⟨_, h, rfl⟩
      xMul_comm := fun j => LinearMap.ext fun f => timesCoordinate φ j (f ()) }
  refine ⟨{ J := Unit, d₀ := fun _ => 0, hom := L, surj := ?_ }⟩
  intro d x hx
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨fun _ => p, fun _ _ => ?_, rfl⟩
  change p ∈ (free A n).grade (d + 0)
  rwa [add_zero]

private theorem clearCoordinate [IsClosedImmersion φ] (j : Fin (n + 1)) (e : ℤ)
    (x : twistFam B φ) (hx : x ∈ (T).grade e) :
    ∃ k : ℕ, ((T).xMul j ^ k) x ∈ (pieces φ).grade (e + k) := by
  by_cases h : 0 ≤ e
  · lift e to ℕ using h
    obtain ⟨k, p, hp, eq⟩ :=
      exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion φ e x hx j
    refine ⟨k, ?_⟩
    rw [← Nat.cast_add]
    have mem := (mem_homogeneousSubmodule _ _).mpr hp
    refine Submodule.mem_map.mpr ⟨p, ?_, ?_⟩
    · change p ∈ freeGrade A n ↑(e + k)
      rwa [freeGrade_of_nonneg A n (Int.natCast_nonneg _), Int.toNat_natCast]
    apply degreeExt φ (supported φ mem)
    · rw [Nat.cast_add]
      exact xMul_pow_mem_grade T j k e x hx
    rw [atDegree φ _ mem]
    exact _root_.funext fun i => (eq i).symm
  · have vanish : x = 0 := degreeExt φ hx (Submodule.zero_mem _) (hx.2.1 (lt_of_not_ge h))
    refine ⟨0, ?_⟩
    rw [vanish, pow_zero]
    change (0 : (T).M) ∈ _
    exact Submodule.zero_mem _

private theorem onH0 [IsClosedImmersion φ] (d : ℤ) :
    Function.Surjective (GradedModule.Hom.HMap ((inclusion φ).shift d) 0) := by
  refine (GradedModule.Hom.HMap_bijective_of_saturated ((inclusion φ).shift d)
    (fun _ _ eq => eq) ?_ 0).surjective
  intro j e x hx
  obtain ⟨k, mem⟩ := clearCoordinate φ j (e + d) x hx
  rw [add_right_comm] at mem
  exact ⟨k, _, mem, rfl⟩

private theorem readChart (d : ℕ) (x y : ((T).shift d).grade 0)
    (eq : augmentation ((T).shift d) x = augmentation ((T).shift d) y) (i : Fin (n + 1)) :
    x.val d i = y.val d i := by
  have atChart := congrArg (fun c : H ((T).shift d) 0 => c.val (Twist.vtx i)) eq
  change zeroSectionMap ((T).shift d) (Idx.img n (Twist.vtx i)) x =
    zeroSectionMap ((T).shift d) (Idx.img n (Twist.vtx i)) y at atChart
  obtain ⟨a, ha, cross⟩ := (sec_mk_eq _ _).mp atChart
  have single : a = Pi.single i (a i) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h]
    apply ha j
    intro hj
    obtain ⟨t, _, e⟩ := Finset.mem_image.mp hj
    exact h e.symm
  change monMul T (a + 0) x.val = monMul T (a + 0) y.val at cross
  rw [add_zero, single, monMul_single] at cross
  have fixed (z : twistFam B φ) : (((T).xMul i ^ a i) z) (d + (a i : ℤ)) i = z d i := by
    rw [xMul_pow_apply, add_sub_cancel_right, frameUnit_self, map_one, one_pow, one_mul]
  exact (fixed x.val).symm.trans ((congrArg
    (fun z : twistFam B φ => z (d + (a i : ℤ)) i) cross).trans (fixed y.val))

end PolynomialPieces

open PolynomialPieces in
theorem exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] :
    ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
      ∀ x : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι,
        x ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (d : ℤ) →
        ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          ∀ i : Fin (n + 1),
            x (d : ℤ) i =
              rO
                (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤
                  ProjSpace.pullbackChart ι i)
                ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                  (MvPolynomial.X i)))
                  (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                    (MvPolynomial.X i)
                    (HomogeneousLocalization.mk
                      { deg := d
                        num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                        den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d
                          _).mpr
                          (MvPolynomial.isHomogeneous_X_pow i d)⟩
                        den_mem := ⟨d, rfl⟩ }))) := by
  obtain ⟨b, liftAll⟩ := exists_twist_bound_surjective_augmentation (pieces ι) (finite ι)
  refine ⟨b.toNat, fun d hd x hx => ?_⟩
  let D := twistGradedModule ι (ι ≫ ProjSpace.π A n)
  let z : (D.shift d).grade 0 := ⟨x, by
    change x ∈ D.grade (0 + d)
    rw [zero_add]
    exact hx⟩
  obtain ⟨c, hc⟩ := onH0 ι d (augmentation (D.shift d) z)
  obtain ⟨y, rfl⟩ := liftAll d (by omega) c
  rw [augmentation_naturality] at hc
  have mem : y.val ∈ (pieces ι).grade (0 + d) := y.property
  rw [zero_add] at mem
  obtain ⟨p, hp, eq⟩ := mem
  change p ∈ freeGrade A n d at hp
  rw [freeGrade_of_nonneg A n (Int.natCast_nonneg _), Int.toNat_natCast] at hp
  refine ⟨p, (mem_homogeneousSubmodule _ _).mp hp, fun i => ?_⟩
  have h := readChart ι d _ z hc i
  change y.val d i = x d i at h
  erw [← eq, atDegree ι d hp] at h
  exact h.symm

end AlgebraicGeometry.ProjSpace
