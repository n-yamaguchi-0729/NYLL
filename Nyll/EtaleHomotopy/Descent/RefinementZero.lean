/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementAcyclic

/-!
# Degree-zero descent for the complex of sections

The constant sheaf is the cokernel of the first differential of the
hypercover resolution. Applying the universal properties at the terminal
object and at the two lowest levels turns this cokernel into the kernel
diagram for sections. No injectivity assumption on the sheaf is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.Hypercover

variable {X : Scheme.{u}} (U : Hypercover X) (F : LevelSheaf X)

/-- Restrict a global section to the vertices of a hypercover. -/
def sectionAugmentation :
    (levelSections X).obj F ⟶ ((sectionCochains F.obj).obj (op U)).X 0 :=
  F.obj.map ((isTerminalIdentity X).from (U.levelOpen 0)).op

/-- Under the representing equivalences, the augmentation of the resolution
is the restriction of global sections to the vertices. -/
theorem sheafResolutionHomEquiv_augmentation (R : Ab.{u + 1})
    (f : (U.sheafResolution R).obj 0 ⟶ F) :
    U.sheafResolutionHomEquiv R 0 F ((U.sheafResolution R).d 0 ≫ f) =
      (constantSheafAdj X.smallEtaleTopology _ (isTerminalIdentity X)).homEquiv R F f ≫
        U.sectionAugmentation F := by
  let a := sheafificationAdjunction X.smallEtaleTopology Ab.{u + 1}
  let g : (Functor.const _).obj R ⟶ F.obj := a.homEquiv _ F f
  let t := (isTerminalIdentity X).from (U.levelOpen 0)
  calc
    _ = U.chainHomEquiv R 0 F.obj (U.chainε R ≫ g) :=
      congrArg (U.chainHomEquiv R 0 F.obj) (a.homEquiv_naturality_left (U.chainε R) f)
    _ = g.app (op (U.levelOpen 0)) := by
      change (U.sections (U.levelOpen 0).hom).ιChainComplex (U.universalSimplex 0) ≫
        chainAugmentation _ R ≫ g.app _ = _
      erw [ι_chainAugmentation_assoc]
      rfl
    _ = g.app (op (Scheme.Etale.mk (𝟙 X))) ≫ F.obj.map t.op :=
      (Category.id_comp _).symm.trans (g.naturality t.op)
    _ = _ := by
      unfold constantSheafAdj
      erw [Adjunction.comp_homEquiv, Equiv.trans_apply]
      change _ = (𝟙 R ≫ g.app (op (Scheme.Etale.mk (𝟙 X)))) ≫ F.obj.map t.op
      rw [Category.id_comp]

/-- The restriction of a global section is a cocycle. -/
@[reassoc]
theorem sectionAugmentation_d :
    U.sectionAugmentation F ≫ ((sectionCochains F.obj).obj (op U)).d 0 1 = 0 := by
  let R := (levelSections X).obj F
  let E := (constantSheafAdj X.smallEtaleTopology _ (isTerminalIdentity X)).homEquiv R F
  let f := E.symm (𝟙 R)
  have h : U.sheafResolutionHomEquiv R 0 F ((U.sheafResolution R).d 0 ≫ f) =
      U.sectionAugmentation F :=
    (U.sheafResolutionHomEquiv_augmentation F R f).trans
      ((congrArg (· ≫ U.sectionAugmentation F) (E.apply_symm_apply (𝟙 R))).trans
        (Category.id_comp _))
  erw [← h, ← U.sheafResolutionHomEquiv_d, ← Category.assoc, ExactTower.zero,
    zero_comp, U.sheafResolutionHomEquiv_zero]
  rfl

/-- A global section is determined by its restriction to the vertices. -/
theorem mono_sectionAugmentation : Mono (U.sectionAugmentation F) where
  right_cancellation {R} x y h := by
    let E := (constantSheafAdj X.smallEtaleTopology _ (isTerminalIdentity X)).homEquiv R F
    have he (z : R ⟶ (levelSections X).obj F) :
        U.sheafResolutionHomEquiv R 0 F ((U.sheafResolution R).d 0 ≫ E.symm z) =
          z ≫ U.sectionAugmentation F :=
      (U.sheafResolutionHomEquiv_augmentation F R _).trans
        (congrArg (· ≫ U.sectionAugmentation F) (E.apply_symm_apply z))
    have := (U.sheafResolution R).epi
    apply E.symm.injective
    apply (cancel_epi ((U.sheafResolution R).d 0)).mp
    apply (U.sheafResolutionHomEquiv R 0 F).injective
    exact (he x).trans (h.trans (he y).symm)

/-- The global sections of a sheaf are the kernel of the first cochain differential. -/
def sectionAugmentationIsKernel :
    IsLimit (KernelFork.ofι (U.sectionAugmentation F) (U.sectionAugmentation_d F)) := by
  have := U.mono_sectionAugmentation F
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro R z hz
  let E := U.sheafResolutionHomEquiv R 0 F
  let f := E.symm z
  have ef : U.sheafResolutionHomEquiv R 0 F f = z := E.apply_symm_apply _
  have hf : (U.sheafResolution R).d 1 ≫ f = 0 := by
    apply (U.sheafResolutionHomEquiv R 1 F).injective
    erw [U.sheafResolutionHomEquiv_d, ef, hz, U.sheafResolutionHomEquiv_zero]
    rfl
  let h := (U.sheafResolution R).exact 0
  have := (U.sheafResolution R).epi
  let g := h.desc f hf
  have hg : (U.sheafResolution R).d 0 ≫ g = f := h.g_desc f hf
  exact ⟨(constantSheafAdj X.smallEtaleTopology _ (isTerminalIdentity X)).homEquiv R F g,
    (U.sheafResolutionHomEquiv_augmentation F R g).symm.trans ((congrArg E hg).trans ef)⟩

/-- Global sections identify with the degree-zero cohomology of any hypercover. -/
def sectionCochainsZeroIso :
    (levelSections X).obj F ≅ ((sectionCochains F.obj).obj (op U)).homology 0 :=
  let K := (sectionCochains F.obj).obj (op U)
  (U.sectionAugmentationIsKernel F).conePointUniqueUpToIso
    (K.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0)) ≪≫ K.isoHomologyπ₀

/-- The comparison in degree zero is induced by restriction to the vertices. -/
@[reassoc]
theorem sectionCochainsZeroIso_hom :
    (U.sectionCochainsZeroIso F).hom ≫ ((sectionCochains F.obj).obj (op U)).isoHomologyπ₀.inv ≫
      ((sectionCochains F.obj).obj (op U)).iCycles 0 = U.sectionAugmentation F := by
  let K := (sectionCochains F.obj).obj (op U)
  let e := (U.sectionAugmentationIsKernel F).conePointUniqueUpToIso
    (K.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0))
  change (e.hom ≫ K.isoHomologyπ₀.hom) ≫ K.isoHomologyπ₀.inv ≫ K.iCycles 0 = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (U.sectionAugmentationIsKernel F) (K.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0))
    WalkingParallelPair.zero

end EtaleHomotopy.Hypercover
