/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.AugmentedStalk
public import Nyll.EtaleHomotopy.Site.ExactTower

/-!
# The resolution associated to an étale hypercover

Friedlander, Proposition 3.6. The resolution works with any abelian group
as the coefficient of each simplex. Taking the free group on one generator
recovers the free abelian sheaves represented by the levels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}}


/-- Detect exactness after sheafification on the original presheaf stalks. -/
theorem smallEtale_exact_of_presheafFiber (S : ShortComplex (X.Etaleᵒᵖ ⥤ Ab.{u + 1}))
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (p : Spec (.of K) ⟶ X),
      (S.map (Scheme.pointSmallEtale p).presheafFiber).Exact) :
    (S.map (presheafToSheaf X.smallEtaleTopology Ab.{u + 1})).Exact := by
  apply (S.map (presheafToSheaf X.smallEtaleTopology Ab.{u + 1})).exact_iff_isZero_homology.mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply smallEtale_stalk_hom_ext
  intro K _ _ p
  let Φ := Scheme.pointSmallEtale p
  let F := Φ.sheafFiber (A := Ab.{u + 1})
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have e : ((S.map (presheafToSheaf X.smallEtaleTopology Ab.{u + 1})).map F).Exact :=
    ShortComplex.exact_of_iso (S.mapNatIso (Φ.presheafToSheafCompSheafFiberIso _)).symm (h K p)
  have z := ((ShortComplex.exact_iff_isZero_homology _).mp e).of_iso
    ((S.map (presheafToSheaf X.smallEtaleTopology Ab.{u + 1})).mapHomologyIso F).symm
  exact z.eq_of_src _ _

/-- An epimorphism on every presheaf stalk sheafifies to an epimorphism. -/
theorem smallEtale_epi_of_presheafFiber {A B : X.Etaleᵒᵖ ⥤ Ab.{u + 1}} (f : A ⟶ B)
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (p : Spec (.of K) ⟶ X),
      Epi ((Scheme.pointSmallEtale p).presheafFiber.map f)) :
    Epi ((presheafToSheaf X.smallEtaleTopology Ab.{u + 1}).map f) where
  left_cancellation g k e := by
    apply smallEtale_stalk_hom_ext
    intro K _ _ p
    let Φ := Scheme.pointSmallEtale p
    let a := Φ.presheafToSheafCompSheafFiberIso Ab.{u + 1}
    have := h K p
    apply (cancel_epi (a.inv.app B)).mp
    apply (cancel_epi (Φ.presheafFiber.map f)).mp
    erw [← Category.assoc, ← Category.assoc, a.inv.naturality, Category.assoc, Category.assoc]
    have e' := congrArg (fun t ↦ Φ.sheafFiber.map t) e
    erw [Functor.map_comp, Functor.map_comp] at e'
    exact congrArg (fun t ↦ a.inv.app A ≫ t) e'

namespace Hypercover

variable (U : Hypercover X) (R : Ab.{u + 1})

/-- The augmentation is surjective at every geometric point. -/
theorem epi_augmentation (K : Type u) [Field K] [IsSepClosed K] (p : Spec (.of K) ⟶ X) :
    Epi ((Scheme.pointSmallEtale p).presheafFiber.map (U.chainε R)) := by
  let P : PointFamily.{u} := { ι := PUnit, Ω := fun _ ↦ K }
  have : Epi (chainAugmentation (U.sections p) R) :=
    epi_of_isColimit_cofork (U.sections_augmentationIsCokernel (P := P) (i := default) p R)
  rw [← epi_comp_iff_of_isIso _ (constantGermIso R p).hom]
  rw [U.chainStalkIso_ε]
  infer_instance

/-- Exactness at the sheaf of vertices. -/
theorem exact_vertices :
    ((ShortComplex.mk _ _ (U.chainBoundary_ε R)).map
      (presheafToSheaf X.smallEtaleTopology Ab.{u + 1})).Exact := by
  apply smallEtale_exact_of_presheafFiber
  intro K _ _ p
  let P : PointFamily.{u} := { ι := PUnit, Ω := fun _ ↦ K }
  let S := ShortComplex.mk _ _ (d_chainAugmentation (U.sections p) R)
  have h : S.Exact := S.exact_of_g_is_cokernel
    (U.sections_augmentationIsCokernel (P := P) (i := default) p R)
  refine (ShortComplex.exact_iff_of_iso ?_).mpr h
  exact ShortComplex.isoMk
    (U.chainStalkIso R p 1) (U.chainStalkIso R p 0) (constantGermIso R p)
    (U.chainStalkIso_boundary R p 0).symm (U.chainStalkIso_ε R p).symm

/-- Positive-degree exactness of the sheafified chains. -/
theorem exact_higher (n : ℕ) :
    ((ShortComplex.mk _ _ (U.chainBoundary_comp R n)).map
      (presheafToSheaf X.smallEtaleTopology Ab.{u + 1})).Exact := by
  apply smallEtale_exact_of_presheafFiber
  intro K _ _ p
  let P : PointFamily.{u} := { ι := PUnit, Ω := fun _ ↦ K }
  let C := (U.sections p).chainComplex R
  have h := (C.exactAt_iff' (n + 2) (n + 1) n
    (ChainComplex.prev ℕ _) (ChainComplex.next_nat_succ n)).mp
      (U.sections_exactAt_succ (P := P) (i := default) p R n)
  refine (ShortComplex.exact_iff_of_iso ?_).mpr h
  exact ShortComplex.isoMk (U.chainStalkIso R p (n + 2)) (U.chainStalkIso R p (n + 1))
    (U.chainStalkIso R p n) (U.chainStalkIso_boundary R p (n + 1)).symm
    (U.chainStalkIso_boundary R p n).symm

/-- Terms of the augmented complex, with the constant presheaf in degree zero. -/
def augmentedTerm : ℕ → X.Etaleᵒᵖ ⥤ Ab.{u + 1}
  | 0 => (Functor.const _).obj R
  | n + 1 => U.chainTerm R n

/-- The augmentation followed by the positive differentials. -/
def augmentedBoundary : ∀ n, U.augmentedTerm R (n + 1) ⟶ U.augmentedTerm R n
  | 0 => U.chainε R
  | n + 1 => U.chainBoundary R n

theorem augmentedBoundary_comp (n : ℕ) :
    U.augmentedBoundary R (n + 1) ≫ U.augmentedBoundary R n = 0 := by
  cases n with
  | zero => exact U.chainBoundary_ε R
  | succ n => exact U.chainBoundary_comp R n

/-- The augmented sheaf resolution of a constant abelian sheaf by an arbitrary
étale hypercover of a scheme (Friedlander, Proposition 3.6). -/
def sheafResolution : ExactTower (LevelSheaf X) where
  obj i := (presheafToSheaf X.smallEtaleTopology Ab.{u + 1}).obj (U.augmentedTerm R i)
  d i := (presheafToSheaf X.smallEtaleTopology Ab.{u + 1}).map (U.augmentedBoundary R i)
  zero i := by erw [← Functor.map_comp, augmentedBoundary_comp, Functor.map_zero]
  exact i := by
    cases i with
    | zero => exact U.exact_vertices R
    | succ n => exact U.exact_higher R n
  epi := smallEtale_epi_of_presheafFiber (U.chainε R) (U.epi_augmentation R)

/-- The augmentation target is the constant sheaf. -/
theorem sheafResolution_zero :
    (U.sheafResolution R).obj 0 = (constantSheaf X.smallEtaleTopology Ab.{u + 1}).obj R := rfl

/-- Each term of the resolution represents sections on the corresponding level,
with values tested by the coefficient group. -/
def sheafResolutionHomEquiv (n : ℕ) (F : LevelSheaf X) :
    ((U.sheafResolution R).obj (n + 1) ⟶ F) ≃ (R ⟶ F.obj.obj (op (U.levelOpen n))) :=
  ((sheafificationAdjunction X.smallEtaleTopology Ab.{u + 1}).homEquiv (U.chainTerm R n) F).trans
    (U.chainHomEquiv R n F.obj)

end Hypercover

end EtaleHomotopy
