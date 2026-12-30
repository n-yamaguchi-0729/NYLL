/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.EtaleAcyclic
public import Nyll.EtaleHomotopy.Site.CollapsedCouple

/-!
# The edge isomorphism for sheaves with acyclic restrictions

For such sheaves the spectral sequence of Proposition 2.4 gives the
cohomology of the alternating complex of sections on whole levels.
In particular this yields both directions of the acyclicity criterion
for sheaves with injective restrictions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen SimplexResolution

/-- The representability equivalence for the sheafified terms preserves addition. -/
theorem SimplexResolution.sheafHomEquiv_add (X : SimplicialObject Scheme.{u})
    (R : Ab.{u + 1}) (n : ℕ) (I : AbelianSheaf X)
    (f g : (sheafTower X R).obj (n + 1) ⟶ I) :
    sheafHomEquiv X R n I (f + g) = sheafHomEquiv X R n I f + sheafHomEquiv X R n I g := by
  unfold sheafHomEquiv
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Adjunction.homAddEquiv_add]
  let T := (whole X).obj (op ⦋n⦌)
  let e := (sheafificationAdjunction (etaleTopology X) Ab.{u + 1}).homEquiv (term X R n) I
  exact Preadditive.comp_add _ _ _ (ι R T (𝟙 _)) ((e f).app (op T)) ((e g).app (op T))

variable {X : SimplicialObject Scheme.{u}} (F : AbelianSheaf X)

/-- The additive bottom-row comparison. -/
def etaleBottomAddEquiv (p : ℕ) :
    ((integerResolution X).extCouple F).E p 0 ≃+ (wholeCochains F.obj).X p :=
  Ext.addEquiv₀.trans ((AddEquiv.mk
    (sheafHomEquiv X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p F)
    (sheafHomEquiv_add _ _ _ _)).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _))

/-- The bottom row with its differential is the alternating complex. -/
def etaleBottomRow :
    InitialCouple.BottomRow ((integerResolution X).extCouple F) (wholeCochains F.obj) where
  e := etaleBottomAddEquiv F
  d := etaleBottomEquiv_d F

/-- The degree-zero comparison holds for every abelian sheaf. -/
def etaleWholeCochainsZeroIso :
    (wholeCochains F.obj).homology 0 ≅ (cohomology X 0).obj F :=
  (etaleBottomRow F).homologyZeroIso

/-- The edge isomorphism of the spectral sequence when all the rows are acyclic. -/
def etaleWholeCochainsIso
    (hrows : ∀ p q : ℕ, IsZero ((levelCohomology (X _⦋p⦌) (q + 1)).obj
      ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F))) :
    ∀ n : ℕ, (wholeCochains F.obj).homology n ≅ (cohomology X n).obj F
  | 0 => etaleWholeCochainsZeroIso F
  | p + 1 => (etaleBottomRow F).homologyIso
      (fun i j => IsZero.of_iso (hrows i j) (etaleFirstPage F i (j + 1))) p

/-- With acyclic restrictions, acyclicity of a sheaf is equivalent to
exactness in positive degrees of the alternating complex of sections. -/
theorem cohomology_isZero_iff_of_acyclic_rows
    (hrows : ∀ p q : ℕ, IsZero ((levelCohomology (X _⦋p⦌) (q + 1)).obj
      ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F))) :
    (∀ n : ℕ, IsZero ((cohomology X (n + 1)).obj F)) ↔
      ∀ n, (wholeCochains F.obj).ExactAt (n + 1) := by
  refine ⟨fun h n => ?_, cohomology_isZero_of_acyclic_rows F hrows⟩
  exact ((wholeCochains F.obj).exactAt_iff_isZero_homology (n + 1)).mpr
    (IsZero.of_iso (h n) (etaleWholeCochainsIso F hrows (n + 1)))

/-- Friedlander's criterion for sheaves whose restrictions are injective. -/
theorem cohomology_isZero_iff_of_injective_rows
    [∀ m, Injective ((restrictSheaf X m Ab.{u + 1}).obj F)] :
    (∀ n : ℕ, IsZero ((cohomology X (n + 1)).obj F)) ↔
      ∀ n, (wholeCochains F.obj).ExactAt (n + 1) := by
  apply cohomology_isZero_iff_of_acyclic_rows F
  intro p q
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  exact Ext.subsingleton_of_injective.{u + 1} _
    ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F) q

end EtaleHomotopy
