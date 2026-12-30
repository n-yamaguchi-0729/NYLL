/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibrePath
public import Nyll.EtaleCohomology.Families.LevelTransport
import Nyll.EtaleCohomology.Families.FibreCup
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.FundamentalGroupTheorem
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

/-!
# Transport of cup products between smooth proper fibres

A single geometric path gives transport in every degree and at every
level. Hence it acts on the rational cohomology of actual fibres and
commutes with cup by the restriction of any class on the total space.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard subsingleton_point_group

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    {X T T' : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime]

section

variable
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b)
    (hΩ' : B.Contains (Spec (.of Ω'))) (b' : Spec (.of Ω') ⟶ Y.obj)
    (y' : GeometricPoint (Spec (.of Ω'))) (h' : T' ⟶ Spec (.of Ω')) (e' : T' ⟶ X)
    (sq' : IsPullback e' h' g b')
    (t : finiteEtaleFiberFunctor (y.map b) ≅ finiteEtaleFiberFunctor (y'.map b'))
    (hℓ : IsUnit (ℓ : Γ(X, ⊤))) {i j : ℕ}

/-- Compatibility of path transport with cup by the restriction of a
class on the total space in all degrees and at every finite level. -/
theorem fibrePath_cup
    (r : ℕ) (z : finiteLevelCohomology T ℓ r i) (x : finiteLevelCohomology X ℓ r j) :
    fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ (i + j) r
        (finiteLevelCup T ℓ r i j (i + j) rfl z (finiteLevelCohomologyPullback ℓ e r j x)) =
      finiteLevelCup T' ℓ r i j (i + j) rfl
        (fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ i r z)
        (finiteLevelCohomologyPullback ℓ e' r j x) := by
  obtain ⟨a, ha⟩ := exists_fibre_cup_map g ℓ i r x
  let u (w : finiteLevelCohomology T ℓ r i) :=
    finiteLevelCup T ℓ r i j (i + j) rfl w (finiteLevelCohomologyPullback ℓ e r j x)
  let v (w : finiteLevelCohomology T' ℓ r i) :=
    finiteLevelCup T' ℓ r i j (i + j) rfl w (finiteLevelCohomologyPullback ℓ e' r j x)
  have hu := ha b h e sq
  have hv := ha b' h' e' sq'
  have hc := fibrePath_naturality B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ
    (i := i) (j := i + j) (r := r) (s := r) a u v hu hv z
  dsimp only [u, v] at hc
  exact hc

end

/-- Simultaneous rational comparison of two geometric fibres, commuting
with the cup action of the global cohomology ring. -/
theorem exists_rational_fibre_transport {Y : Scheme.{u}} [ConnectedSpace Y]
    (g : X ⟶ Y) [IsProper g] [Smooth g]
    (b : Spec (.of Ω) ⟶ Y) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X) (sq : IsPullback e h g b)
    (b' : Spec (.of Ω') ⟶ Y) (h' : T' ⟶ Spec (.of Ω')) (e' : T' ⟶ X)
    (sq' : IsPullback e' h' g b') (hℓ : IsUnit (ℓ : Γ(X, ⊤))) :
    ∃ q : ∀ i, rationalEllAdicCohomology ℓ T i ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ T' i,
    ∀ {i j d : ℕ} (hd : i + j = d) (z : rationalEllAdicCohomology ℓ T i)
      (x : rationalEllAdicCohomology ℓ X j),
      q d (rationalEllAdicCup T ℓ i j d hd z (rationalEllAdicCohomologyPullback ℓ e j x)) =
        rationalEllAdicCup T' ℓ i j d hd (q i z) (rationalEllAdicCohomologyPullback ℓ e' j x) := by
  let S : Set Scheme.{u} := {Y, Spec (.of Ω), Spec (.of Ω')}
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small S
  have hY : B.Contains Y := hB Y (Set.mem_insert _ _)
  have hΩ : B.Contains (Spec (.of Ω)) :=
    hB _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hΩ' : B.Contains (Spec (.of Ω')) :=
    hB _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  let U : B.Scheme := ⟨Y, hY⟩
  have : ConnectedSpace U.obj := ‹ConnectedSpace Y›
  -- The fibres are over separably closed fields. Only the auxiliary
  -- geometric points require algebraically closed residue fields.
  let y : GeometricPoint (Spec (.of Ω)) :=
    ⟨AlgebraicClosure Ω, Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω)))⟩
  let y' : GeometricPoint (Spec (.of Ω')) :=
    ⟨AlgebraicClosure Ω', Spec.map (CommRingCat.ofHom (algebraMap Ω' (AlgebraicClosure Ω')))⟩
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace Y (y.map b) (y'.map b')
  let q := fibrePath B U g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ
  have hq := fibrePath_reduction B U g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ
  refine ⟨fun i => rationalFibreEquiv (q i) (hq i), ?_⟩
  intro i j d hd
  subst d
  exact rationalFibreEquiv_cup e e' (i := i) (j := j) (d := i + j) rfl q hq
    (fibrePath_cup B U g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ (i := i) (j := j))

end EtaleCohomology.Families
