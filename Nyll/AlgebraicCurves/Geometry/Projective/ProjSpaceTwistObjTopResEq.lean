/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum

/-! # Diagonal reconstruction of a twisted section from a zero cocycle -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_refl rO_rO)

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_twistObj_top_forall_res_eq_of_mem_H0_twist
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom φ] (m : ℕ)
    (c : (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).cochain (ProjSpace.stdCoverPullback φ) 0)
    (hc : c ∈ (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).H0 (ProjSpace.stdCoverPullback φ)) :
    ∃ g : ProjSpace.twistObj (φ ≫ ProjSpace.π A n) φ m ⊤,
      ∀ s : (ProjSpace.stdCoverPullback φ).Idx 0,
        (ProjSpace.twist (φ ≫ ProjSpace.π A n) φ m).res (le_top : (ProjSpace.stdCoverPullback
          φ).inter s ≤ ⊤) g = c s := by
  let K := stdCoverPullback φ
  let p := φ ≫ ProjSpace.π A n
  let F := twist p φ m
  let v (i : Fin (n + 1)) : K.Idx 0 :=
    ⟨fun _ => ULift.up i, by intro a b h; omega⟩
  have contains (i : Fin (n + 1)) : pullbackChart φ i ≤ K.inter (v i) :=
    le_iInf fun _ => le_rfl
  have r (i : Fin (n + 1)) :
      (⊤ : Z.Opens) ⊓ pullbackChart φ i ≤ K.inter (v i) ⊓ pullbackChart φ i :=
    le_inf (inf_le_right.trans (contains i)) inf_le_right
  let g (i : Fin (n + 1)) := rO (r i) ((c (v i)).val i)
  have agrees (s : K.Idx 0) (i : Fin (n + 1)) {W : Z.Opens}
      (a : W ≤ (⊤ : Z.Opens) ⊓ pullbackChart φ i)
      (b : W ≤ K.inter s ⊓ pullbackChart φ i) :
      rO a (g i) = rO b ((c s).val i) := by
    let D := K.inter (v i) ⊓ K.inter s
    have k : W ≤ D ⊓ pullbackChart φ i :=
      le_inf (le_inf ((a.trans (r i)).trans inf_le_left) (b.trans inf_le_left))
        (b.trans inf_le_right)
    have E := Scheme.Modules.h0_compatible p F K ⟨c, hc⟩ (v i) s
    have eq := congrArg (fun y : twistObj p φ m D => rO k (y.val i)) E
    change rO k (rO (inf_le_inf_right _ (inf_le_left : D ≤ K.inter (v i)))
        ((c (v i)).val i)) =
      rO k (rO (inf_le_inf_right _ (inf_le_right : D ≤ K.inter s))
        ((c s).val i)) at eq
    rw [rO_rO, rO_rO] at eq
    unfold g
    rw [rO_rO]
    exact eq
  have compat : TwistCompat φ m ⊤ g := by
    intro i j
    let D := ((⊤ : Z.Opens) ⊓ pullbackChart φ i) ⊓ pullbackChart φ j
    have di : D ≤ K.inter (v i) ⊓ pullbackChart φ i := inf_le_left.trans (r i)
    have dj : D ≤ K.inter (v i) ⊓ pullbackChart φ j :=
      le_inf (di.trans inf_le_left) inf_le_right
    have eq := congrArg (rO (le_inf di (inf_le_right : D ≤ pullbackChart φ j)))
      ((c (v i)).compat i j)
    simp only [map_mul, map_pow, rO_rO] at eq
    rw [agrees (v i) i inf_le_left di,
      agrees (v i) j (le_inf (inf_le_left.trans inf_le_left) inf_le_right) dj]
    exact eq
  refine ⟨⟨g, compat⟩, fun s => ?_⟩
  apply twistObj.ext
  funext i
  rw [twist_res_val]
  exact (agrees s i (inf_le_inf_right _ le_top) le_rfl).trans (rO_refl _)

end AlgebraicGeometry.ProjSpace
