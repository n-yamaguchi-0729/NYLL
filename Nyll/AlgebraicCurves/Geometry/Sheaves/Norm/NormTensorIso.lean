/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
public import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop
import Mathlib.Tactic.Choose

/-! # Norms of tensor products

Choose charts for both factors and their product on a common cover.
The generator of the third chart is the tensor of the first two.
Multiplicativity of the algebra norm identifies the transition functions.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open NormTransition

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
  (d : ℕ) (hd : ∀ y : Y, π.finrank y = d)

private structure NormPair (π : X ⟶ Y) (d : ℕ) (L M : X.Modules) (U : Y.Opens) where
  left : Chart π d L U
  right : Chart π d M U
  prod : Chart π d (L ⊗ M) U
  first : IsFrameOn left.s (π ⁻¹ᵁ U)
  second : IsFrameOn right.s (π ⁻¹ᵁ U)
  product : prod.s = tensorSections left.s right.s
  lf : IsFrameOn left.sectionOn U
  rf : IsFrameOn right.sectionOn U
  pf : IsFrameOn prod.sectionOn U

include hd in
private theorem pairAt {L M : X.Modules} (a : IsInvertible L) (b : IsInvertible M) (y : Y) :
    ∃ (U : Y.Opens) (_ : NormPair π d L M U), y ∈ U := by
  obtain ⟨V, hv, ⟨v⟩⟩ := a.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite π y
  obtain ⟨W, hw, ⟨w⟩⟩ := b.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite π y
  obtain ⟨p, hp⟩ := exists_isFrameOn_of_pullback_iso_unit (π ⁻¹ᵁ V) v
  obtain ⟨q, hq⟩ := exists_isFrameOn_of_pullback_iso_unit (π ⁻¹ᵁ W) w
  obtain ⟨B, hb, e, basis⟩ := ((IsInvertible.unit X).rank_pushforward π d hd).exists_basis y
  let U := (V ⊓ W) ⊓ B
  have i : π ⁻¹ᵁ U ≤ π ⁻¹ᵁ V := π.preimage_mono (inf_le_left.trans inf_le_left)
  have j : π ⁻¹ᵁ U ≤ π ⁻¹ᵁ W := π.preimage_mono (inf_le_left.trans inf_le_right)
  let r := homOfLE (inf_le_right : U ≤ B)
  let f := fun k => (E π).presheaf.map r.op (e k)
  have hf (T : Y.Opens) (h : T ≤ U) : ∃ b : Module.Basis (Fin d) Γ(Y, T) Γ(E π, T),
      ∀ k, b k = (E π).presheaf.map (homOfLE h).op (f k) := by
    obtain ⟨basisT, spec⟩ := basis T (h.trans inf_le_right)
    refine ⟨basisT, fun k => ?_⟩
    rw [spec]
    change _ = ((E π).presheaf.map r.op ≫ (E π).presheaf.map (homOfLE h).op) (e k)
    rw [← Functor.map_comp] ; rfl
  have hs := (hp.map (homOfLE i)).mono i
  have ht := (hq.map (homOfLE j)).mono j
  obtain ⟨l, el, fl⟩ := normChart π d L U f hf _ hs
  obtain ⟨m, em, fm⟩ := normChart π d M U f hf _ ht
  obtain ⟨n, en, fn⟩ := normChart π d (L ⊗ M) U f hf _ (hs.tensorSections ht)
  exact ⟨U, ⟨l, m, n, el.symm ▸ hs, em.symm ▸ ht, by rw [el, em, en], fl, fm, fn⟩, ⟨hv, hw⟩, hb⟩

include hd in
theorem nonempty_normModule_tensor_iso (L L' : X.Modules)
    (hL : IsInvertible L) (hL' : IsInvertible L') :
    Nonempty (normModule π d (L ⊗ L') ≅ normModule π d L ⊗ normModule π d L') := by
  choose U c mem using pairAt π d hd hL hL'
  have cover : ⨆ i, U i = ⊤ :=
    top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, mem y⟩
  obtain ⟨iso, _⟩ := exists_iso_of_cover_transitions (fun _ _ : Y => True)
    (fun _ _ => Or.inl trivial) U cover (fun i => (c i).prod.sectionOn)
    (fun i => tensorSections (c i).left.sectionOn (c i).right.sectionOn)
    (fun i => (c i).pf) (fun i => (c i).lf.tensorSections (c i).rf) (by
      intro i j _
      let W := U i ⊓ U j
      have l : W ≤ U i := inf_le_left
      have r : W ≤ U j := inf_le_right
      have h := π.preimage_mono l
      obtain ⟨a, ha, _⟩ := (c i).first.existsUnique h h ((c j).left.generator r)
      obtain ⟨b, hb, _⟩ := (c i).second.existsUnique h h ((c j).right.generator r)
      have prod : (c j).prod.generator r = (a * b) • (c i).prod.generator l := by
        unfold Chart.generator at ha hb ⊢
        rw [(c j).product, (c i).product, map_homOfLE_tensorSections,
          map_homOfLE_tensorSections, ← ha, ← hb, tensorSections_smul_pair]
      let : Algebra Γ(Y, W) Γ(X, π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
      refine ⟨Algebra.norm Γ(Y, W) (a * b), ?_, ?_⟩
      · exact ((c i).prod.transition (c j).prod l r (a * b) prod).symm
      · have left := (c i).left.transition (c j).left l r a ha.symm
        have right := (c i).right.transition (c j).right l r b hb.symm
        rw [map_homOfLE_tensorSections, map_homOfLE_tensorSections, left, right,
          tensorSections_smul_pair, map_mul])
  exact ⟨iso⟩

end AlgebraicGeometry.Scheme.Modules
