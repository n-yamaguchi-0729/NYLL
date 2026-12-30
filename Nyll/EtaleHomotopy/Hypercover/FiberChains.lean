/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Prism
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Augmented chains of a geometric fiber

For Friedlander, Proposition 3.6, extension over the two ends of a cylinder
contracts the simplicial set of lifts of a geometric point. Its chains are
homotopy equivalent to the chains of a point. The degree-zero calculation
identifies the cokernel of the first differential with the coefficient group.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

section Augmentation

variable (K : SSet.{u}) (R : Ab.{u + 1})

/-- Send every summand of the group of vertices to the coefficient group. -/
def chainAugmentation : (K.chainComplex R).X 0 ⟶ R :=
  SSet.π₀.fromChainComplexXZero K R ≫ Sigma.desc (fun _ ↦ 𝟙 R)

@[reassoc]
theorem ι_chainAugmentation (x : K _⦋0⦌) :
    K.ιChainComplex x ≫ chainAugmentation K R = 𝟙 R := by
  rw [chainAugmentation, SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc]

theorem d_chainAugmentation : (K.chainComplex R).d 1 0 ≫ chainAugmentation K R = 0 := by
  rw [chainAugmentation, SSet.π₀.d_fromChainComplexXZero_assoc, zero_comp]

/-- The augmentation is natural under maps of simplicial sets. -/
@[reassoc]
theorem chainComplexMap_chainAugmentation {L : SSet.{u}} (f : K ⟶ L) :
    (SSet.chainComplexMap f R).f 0 ≫ chainAugmentation L R = chainAugmentation K R := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ι_chainComplexMap_f_assoc, ι_chainAugmentation, ι_chainAugmentation]

end Augmentation

namespace Hypercover

variable {X : Scheme.{u}} (U : Hypercover X) {P : PointFamily.{u}} {i : P.ι}
  (p : P.spec i ⟶ X)

/-- A vertex of the geometric fiber obtained by extending the empty map. -/
def sectionsPoint : Δ[0] ⟶ U.sections p :=
  (U.extends_mono p (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι default).choose

/-- Any two maps into a geometric fiber are simplicially homotopic. -/
theorem sections_homotopy {K : SSet.{u}} (f g : K ⟶ U.sections p) :
    Nonempty (SSet.Homotopy f g) := by
  let ends (e : Fin 2) := if e = 0 then f else g
  obtain ⟨t, _, ht⟩ := U.extends_prism p ⊥ ends
    (SemiCartesianMonoidalCategory.fst _ _ ≫ default) (fun _ ↦ Subsingleton.elim _ _)
  exact ⟨{ h := t
           h₀ := ht 0
           h₁ := ht 1
           rel := by
             refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
             exact False.elim x.1.property }⟩

/-- In particular, the geometric fiber has exactly one connected component. -/
theorem sections_isConnected : (U.sections p).IsConnected := by
  refine (SSet.isConnected_iff _).mpr ⟨⟨?_⟩, SSet.nonempty_of_hom (U.sectionsPoint p)⟩
  intro a b
  obtain ⟨x, rfl⟩ := a.mk_surjective
  obtain ⟨y, rfl⟩ := b.mk_surjective
  obtain ⟨H⟩ := U.sections_homotopy p (SSet.const x) (𝟙 _)
  have h (z : U.sections p _⦋0⦌) :=
    SSet.π₀.sound (SSet.Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z)
  exact (h x).symm.trans (h y)

variable (R : Ab.{u + 1})

/-- The chains of a geometric fiber retract up to homotopy onto those of a point. -/
def sectionsChainHomotopyEquiv :
    HomotopyEquiv ((U.sections p).chainComplex R) ((Δ[0] : SSet.{u}).chainComplex R) := by
  let π := SSet.stdSimplex.isTerminalObj₀.from (U.sections p)
  let s := U.sectionsPoint p
  let F := (SSet.chainComplexFunctor.{u} Ab.{u + 1}).obj R
  refine ⟨F.map π, F.map s, ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id (U.sections p)]
    exact (U.sections_homotopy p (π ≫ s) (𝟙 _)).some.chainComplexMap R
  · exact Homotopy.ofEq (by rw [← F.map_comp, show s ≫ π = 𝟙 _ from SSet.stdSimplex.ext₀,
      F.map_id])

/-- Positive homology vanishes by the contraction and the extra degeneracy of the point. -/
theorem sections_exactAt_succ (n : ℕ) :
    ((U.sections p).chainComplex R).ExactAt (n + 1) := by
  let e := SSet.Augmented.StandardSimplex.extraDegeneracy.{u} ⦋0⦌
  let h := (U.sectionsChainHomotopyEquiv p R).trans ((e.map (sigmaConst.obj R)).homotopyEquiv)
  exact (quasiIsoAt_iff_exactAt' h.hom (n + 1)
    (ChainComplex.exactAt_succ_single_obj _ _)).mp inferInstance

/-- Exactness at vertices, including surjectivity of the augmentation. -/
def sections_augmentationIsCokernel :
    IsColimit (CokernelCofork.ofπ (chainAugmentation (U.sections p) R)
      (d_chainAugmentation (U.sections p) R)) := by
  let K := U.sections p
  have : K.IsConnected := U.sections_isConnected p
  have : IsIso (K.homology₀ε R) := inferInstance
  unfold SSet.homology₀ε at this
  rw [isIso_comp_left_iff] at this
  have : IsIso (Sigma.desc (fun _ : K.π₀ ↦ 𝟙 R)) := this
  let e := asIso (Sigma.desc (fun _ : K.π₀ ↦ 𝟙 R))
  refine IsColimit.ofIsoColimit (K.isColimitCokernelCoforkChainComplexDOneZero R) ?_
  exact Cofork.ext e rfl

end Hypercover

end EtaleHomotopy
