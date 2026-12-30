module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.GaloisCohomology.Cyclic.IntegralTateCupConnecting
public import Nyll.GaloisCohomology.Cyclic.IntegralTateThreeByThree

/-!
# The first-variable Tate cup rule for split coefficient sequences

The two tensor boundaries anticommute. In an upward or downward shift of
the second variable this sign cancels the change in the degree of the
first variable under its connecting map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped RepTensor

namespace IntegralGroupCohomology.Universe

variable {G : Type u} [Group G] [Fintype G]

/-- The diagram whose rows are left tensors of `T` and whose columns are
right tensors of `S`. -/
private def tensorDiagram (S T : ShortComplex (Rep.{u} ℤ G)) :
    ShortComplex (ShortComplex (Rep.{u} ℤ G)) :=
  ShortComplex.mk (T.mapNatTrans (Rep.diagonalTensorLeftNatTrans S.f))
    (T.mapNatTrans (Rep.diagonalTensorLeftNatTrans S.g)) (by
      apply ShortComplex.hom_ext
      all_goals
        change (Rep.diagonalTensorRight _).map S.f ≫ (Rep.diagonalTensorRight _).map S.g = 0
        rw [← Functor.map_comp, S.zero, Functor.map_zero])

/-- The signed equality of the two composites in the actual tensor diagram. -/
private theorem tensorBoundary_anticommute {S T : ShortComplex (Rep.{u} ℤ G)}
    (s : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    (t : (T.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting) (n : ℤ)
    (c : tate (S.X₃ ⊗ᵣ T.X₃) n) :
    tateδ (Rep.tensorRight_shortExact_of_forget_splitting T.X₁ s) (n + 1)
        (tateδ (Rep.tensorLeft_shortExact_of_forget_splitting S.X₃ t) n c) =
      -tateδ (Rep.tensorLeft_shortExact_of_forget_splitting S.X₁ t) (n + 1)
        (tateδ (Rep.tensorRight_shortExact_of_forget_splitting T.X₃ s) n c) := by
  have key := tateδ_comp_δ_eq_neg (tensorDiagram S T)
    (Rep.tensorLeft_shortExact_of_forget_splitting S.X₁ t)
    (Rep.tensorLeft_shortExact_of_forget_splitting S.X₂ t)
    (Rep.tensorLeft_shortExact_of_forget_splitting S.X₃ t)
    (Rep.tensorRight_shortExact_of_forget_splitting T.X₁ s)
    (Rep.tensorRight_shortExact_of_forget_splitting T.X₂ s)
    (Rep.tensorRight_shortExact_of_forget_splitting T.X₃ s) n
  exact ConcreteCategory.congr_hom key c

private theorem boundary_smul_units {S : ShortComplex (Rep.{u} ℤ G)}
    (hS : S.ShortExact) (n : ℤ) (a : ℤˣ) (c : tate S.X₃ n) :
    tateδ hS n (a • c) = a • tateδ hS n c := by
  simp only [Units.smul_def]
  exact (tateδ hS n).hom.toAddMonoidHom.map_zsmul (a : ℤ) c

private theorem boundarySign_succ {V : Type*} [AddCommGroup V]
    (p : ℤ) (x : V) : p.negOnePow • (-x) = (p + 1).negOnePow • x := by
  change (p.negOnePow : ℤ) • (-x) = ((p + 1).negOnePow : ℤ) • x
  rw [Int.negOnePow_succ]
  change (p.negOnePow : ℤ) • (-x) = -(p.negOnePow : ℤ) • x
  exact (zsmul_neg x (p.negOnePow : ℤ)).trans (neg_zsmul x (p.negOnePow : ℤ)).symm

/-- The left boundary of a right shift is the signed right boundary of the
left boundary. The sign comes from the tensor diagram's anticommutation. -/
private theorem cupBoundaryLeft_right_shift {S T : ShortComplex (Rep.{u} ℤ G)}
    (hT : T.ShortExact) (s : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    (t : (T.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    {p q r : ℤ} (h : p + q = r) (x : tate S.X₃ p) (y : tate T.X₃ q) :
    tateδ (Rep.tensorRight_shortExact_of_forget_splitting T.X₁ s) (r + 1)
        (tateCup S.X₃ T.X₁ p (q + 1) (r + 1) (by omega) x (tateδ hT q y)) =
      (p + 1).negOnePow • tateδ (Rep.tensorLeft_shortExact_of_forget_splitting S.X₁ t) (r + 1)
        (tateδ (Rep.tensorRight_shortExact_of_forget_splitting T.X₃ s) r
          (tateCup S.X₃ T.X₃ p q r h x y)) := by
  erw [tateCup_connecting_right S.X₃ hT t h x y, boundary_smul_units,
    tensorBoundary_anticommute s t, boundarySign_succ]
  rfl

private theorem descendCup {S T : ShortComplex (Rep.{u} ℤ G)}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (s : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    (t : (T.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    {p q r : ℤ} (h : p + q = r) (x : tate S.X₃ p) (y : tate T.X₃ q)
    (inj : Function.Injective (tateδ (Rep.tensorLeft_shortExact_of_forget_splitting S.X₁ t)
      (r + 1)))
    (step : ∀ (C : Rep.{u} ℤ G) (d : ℤ) (e : p + (q + 1) = d) (z : tate C (q + 1)),
      tateδ (Rep.tensorRight_shortExact_of_forget_splitting C s) d
          (tateCup S.X₃ C p (q + 1) d e x z) =
        tateCup S.X₁ C (p + 1) (q + 1) (d + 1) (by omega) (tateδ hS p x) z) :
    tateδ (Rep.tensorRight_shortExact_of_forget_splitting T.X₃ s) r
        (tateCup S.X₃ T.X₃ p q r h x y) =
      tateCup S.X₁ T.X₃ (p + 1) q (r + 1) (by omega) (tateδ hS p x) y := by
  apply inj
  apply (MulAction.toPerm (p + 1).negOnePow).injective
  exact (cupBoundaryLeft_right_shift hT s t h x y).symm.trans
    ((step T.X₁ (r + 1) (by omega) (tateδ hT q y)).trans
      (tateCup_connecting_right S.X₁ hT t (by omega : (p + 1) + q = r + 1)
      (tateδ hS p x) y))

private theorem tensorInd_injective (A C : Rep.{u} ℤ G) (n : ℤ) :
    Function.Injective (tateδ (Rep.tensorLeft_shortExact_of_forget_splitting A
      (Rep.indShiftSequence_forget_splitting C)) n) :=
  (tensorIndShiftEquiv A C n).injective

/-- In every integer bidegree, the actual connecting map for a sequence split
on the underlying modules commutes with the cup product in its first variable. -/
theorem tateCup_connecting_left (B : Rep.{u} ℤ G) {S : ShortComplex (Rep.{u} ℤ G)}
    (hS : S.ShortExact) (s : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting)
    {p q r : ℤ} (h : p + q = r) (x : tate S.X₃ p) (y : tate B q) :
    tateCup S.X₁ B (p + 1) q (r + 1) (by omega) (tateδ hS p x) y =
      tateδ (Rep.tensorRight_shortExact_of_forget_splitting B s) r
        (tateCup S.X₃ B p q r h x y) := by
  symm
  let P (i : ℤ) := ∀ (C : Rep.{u} ℤ G) (d : ℤ) (e : p + i = d) (z : tate C i),
    tateδ (Rep.tensorRight_shortExact_of_forget_splitting C s) d (tateCup S.X₃ C p i d e x z) =
      tateCup S.X₁ C (p + 1) i (d + 1) (by omega) (tateδ hS p x) z
  suffices all : P q from all B r h y
  refine Int.inductionOn' (motive := P) q 0 ?_ ?_ ?_
  · intro C d e z
    have hd : d = p := e.symm.trans (add_zero p)
    cases hd
    rw [tateCup_zero_right, tateCup_zero_right]
    exact (tateCupZeroRight_connecting_left C hS
      (Rep.tensorRight_shortExact_of_forget_splitting C s) p x z).symm
  · intro i _ ih C d e z
    obtain rfl : d = p + i + 1 := by omega
    obtain ⟨v, rfl⟩ := (coindShiftUpEquiv C i).surjective z
    let D := Rep.coindShiftSequence_shortExact C
    let b := Rep.coindShiftSequence_forget_splitting C
    have shift := cupBoundaryLeft_right_shift D s b (p := p) (q := i) (r := p + i) rfl x v
    erw [ih (Rep.coindShiftUp C) (p + i) rfl v] at shift
    exact shift.trans (tateCup_connecting_right S.X₁ D b
      (by omega : (p + 1) + i = p + i + 1) (tateδ hS p x) v).symm
  · intro i _ ih C d e z
    have next : P (i - 1 + 1) := (sub_add_cancel i 1).symm ▸ ih
    let D := Rep.indShiftSequence_shortExact C
    let b := Rep.indShiftSequence_forget_splitting C
    exact descendCup hS D s b e x z (tensorInd_injective S.X₁ C (d + 1)) next

end IntegralGroupCohomology.Universe
