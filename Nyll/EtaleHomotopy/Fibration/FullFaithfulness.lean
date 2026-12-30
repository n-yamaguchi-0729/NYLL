/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FrameComparison
public import Nyll.EtaleHomotopy.Fibration.Equivalence

/-!
# Gauge transformations and morphisms of principal fibrations

A change of frame relating two cocycles comes from a unique
equivariant isomorphism of the corresponding principal fibrations.
Composition of the isomorphisms corresponds to multiplication of
the vertex labels, in the order given by the right action.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration

open Labels RightSpace

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}}
  (P Q R : PrincipalFibration G X) (U : SimplicialHypercover X)
  (C : P.descent.Frame U.augmentation) (D : Q.descent.Frame U.augmentation)
  (B : R.descent.Frame U.augmentation)

/-- An unpointed gauge transformation determines a unique isomorphism. -/
theorem existsUnique_iso_of_gauge (a : Labels (U.diagonal _⦋0⦌) G)
    (h : D.word * pull (U.diagonal.δ 1) a = pull (U.diagonal.δ 0) a * C.word) :
    ∃! φ : P.toRightSpace.Iso Q.toRightSpace,
      Q.descent.shift D.s a = C.s ≫ φ.e.hom.app (op ⦋0⦌) := by
  have hw : C.word = (D.change a).word := by
    rw [PrincipalDescent.Frame.word_change, mul_assoc, eq_inv_mul_iff_mul_eq, h]
  obtain ⟨φ, hφ⟩ := C.exists_hom _ hw
  refine ⟨liftIso φ, ?_, ?_⟩
  · change (D.change a).s = C.s ≫ liftAt φ (op ⦋0⦌)
    rw [liftAt_zero]
    exact hφ.symm
  · intro ψ hψ
    let e := P.descentMap (Q := Q) ψ
    have he : e.toIso = φ.toIso := (C.existsUnique_vertex_iso _ hw).unique hψ.symm hφ
    apply ext_vertex (P := P) (Q := Q)
    change e.e.hom = liftAt φ (op ⦋0⦌)
    rw [liftAt_zero]
    exact congrArg (fun i : P.descent.toRightSpace.Iso Q.descent.toRightSpace => i.e.hom) he

/-- The comparison of two frames expressed in the target trivialization. -/
def gaugeLabel (φ : P.toRightSpace.Iso Q.toRightSpace) : Labels (U.diagonal _⦋0⦌) G :=
  (D.trivializes.transitive (C.s ≫ (P.descentMap (Q := Q) φ).e.hom)
    (by rw [Category.assoc, (P.descentMap (Q := Q) φ).over, C.over])).choose

theorem shift_gaugeLabel (φ : P.toRightSpace.Iso Q.toRightSpace) :
    Q.descent.shift D.s (P.gaugeLabel Q U C D φ) = C.s ≫ φ.e.hom.app (op ⦋0⦌) :=
  (D.trivializes.transitive (C.s ≫ (P.descentMap (Q := Q) φ).e.hom)
    (by rw [Category.assoc, (P.descentMap (Q := Q) φ).over, C.over])).choose_spec

theorem gaugeLabel_equation (φ : P.toRightSpace.Iso Q.toRightSpace) :
    D.word * pull (U.diagonal.δ 1) (P.gaugeLabel Q U C D φ) =
      pull (U.diagonal.δ 0) (P.gaugeLabel Q U C D φ) * C.word :=
  C.gauge_equation D (P.descentMap (Q := Q) φ) (P.shift_gaugeLabel Q U C D φ)

/-- The set of equivariant isomorphisms is precisely the set of gauge transformations. -/
def gaugeEquiv : P.toRightSpace.Iso Q.toRightSpace ≃
    {a : Labels (U.diagonal _⦋0⦌) G //
      D.word * pull (U.diagonal.δ 1) a = pull (U.diagonal.δ 0) a * C.word} where
  toFun φ := ⟨P.gaugeLabel Q U C D φ, P.gaugeLabel_equation Q U C D φ⟩
  invFun a := (P.existsUnique_iso_of_gauge Q U C D a.val a.property).exists.choose
  left_inv φ := (P.existsUnique_iso_of_gauge Q U C D _ (P.gaugeLabel_equation Q U C D φ)).unique
    (P.existsUnique_iso_of_gauge Q U C D _ (P.gaugeLabel_equation Q U C D φ)).exists.choose_spec
    (P.shift_gaugeLabel Q U C D φ)
  right_inv a := Subtype.ext (D.trivializes.free_self
    ((P.shift_gaugeLabel Q U C D _).trans
      (P.existsUnique_iso_of_gauge Q U C D a.val a.property).exists.choose_spec.symm))

theorem gaugeLabel_refl :
    P.gaugeLabel P U C C (RightSpace.Iso.refl _) = 1 := by
  apply C.trivializes.free_self
  rw [shift_gaugeLabel, shift_one]
  exact Category.comp_id _

theorem gaugeLabel_trans (φ : P.toRightSpace.Iso Q.toRightSpace)
    (ψ : Q.toRightSpace.Iso R.toRightSpace) :
    P.gaugeLabel R U C B (φ.trans ψ) =
      Q.gaugeLabel R U D B ψ * P.gaugeLabel Q U C D φ := by
  apply B.trivializes.free_self
  rw [shift_gaugeLabel, shift_mul, shift_gaugeLabel]
  let e := Q.descentMap (Q := R) ψ
  change C.s ≫ φ.e.hom.app (op ⦋0⦌) ≫ e.e.hom =
    R.descent.shift (D.s ≫ e.e.hom) _
  erw [← Category.assoc, ← P.shift_gaugeLabel Q U C D φ, shift_map _ _ e.equivariant]

end EtaleHomotopy.PrincipalFibration
