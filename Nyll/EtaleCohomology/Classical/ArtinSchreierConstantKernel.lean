/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ArtinSchreierSheaf
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnity
public import Nyll.GaloisCohomology.ArtinSchreier.RootCharacter

/-!
# Constant prime coefficients are the actual Artin--Schreier kernel

The proof uses the existing constant-Kummer-kernel method: residue-field roots are
constants, simple-root uniqueness holds in each ordinary local ring, and equality of germs
gives a Zariski neighborhood. For X^p-X the derivative is -1. No reducedness or Henselian
assumption is needed.

This identifies the kernel in the preceding actual short exact sequence with the original
constant Z/p sheaf, for arbitrary schemes over F_p.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ValuationTheory.DiscreteValuationField

namespace EtaleCohomology

variable (p : ℕ) [Fact p.Prime] {X : Scheme}

/-- The structural map from the prime field makes p zero in global sections. -/
theorem artinSchreier_baseChar (c : X ⟶ Spec (.of (ZMod p))) :
    (p : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast (rootScalarSections c) p, CharP.cast_eq_zero, map_zero]

/-- Structural scalar sections retain their actual composition law. -/
theorem artinSchreier_scalar_comp {Y : Scheme}
    (c : X ⟶ Spec (.of (ZMod p))) (f : Y ⟶ X) :
    rootScalarSections (f ≫ c) = f.appTop.hom.comp (rootScalarSections c) := by
  unfold rootScalarSections
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- The original prime-field constants as additive global sections. -/
def constantPrimeToAdditivePresheaf (c : X ⟶ Spec (.of (ZMod p))) :
    (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p)) ⟶
      (etaleAdditiveGroupSheaf X).obj where
  app V := AddCommGrpCat.ofHom (rootScalarSections (V.unop.hom ≫ c)).toAddMonoidHom
  naturality {V W} f := by
    apply ConcreteCategory.hom_ext
    intro z
    change rootScalarSections (W.unop.hom ≫ c) z =
      f.unop.left.appTop (rootScalarSections (V.unop.hom ≫ c) z)
    have hc : W.unop.hom ≫ c = f.unop.left ≫ (V.unop.hom ≫ c) :=
      (congrArg (fun a => a ≫ c) f.unop.w).symm.trans (Category.assoc _ _ _)
    rw [hc, artinSchreier_scalar_comp]
    rfl

/-- The structural map from the actual constant sheaf to the additive sheaf. -/
def constantPrimeToAdditive (c : X ⟶ Spec (.of (ZMod p))) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of (ZMod p)) ⟶ etaleAdditiveGroupSheaf X :=
  ⟨sheafifyLift X.smallEtaleTopology (constantPrimeToAdditivePresheaf p c)
    (etaleAdditiveGroupSheaf X).property⟩

/-- The sheafified structural map agrees with the original constant sections. -/
theorem constantPrimeToAdditive_fac (c : X ⟶ Spec (.of (ZMod p))) :
    toSheafify X.smallEtaleTopology
        ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p))) ≫
      (constantPrimeToAdditive p c).hom = constantPrimeToAdditivePresheaf p c :=
  toSheafify_sheafifyLift _ _ _

/-- Original prime-field constants are killed by Frobenius minus the identity. -/
theorem constantPrimeToAdditive_artinSchreier (c : X ⟶ Spec (.of (ZMod p))) :
    constantPrimeToAdditive p c ≫
      etaleArtinSchreier X p (artinSchreier_baseChar p c) = 0 := by
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p))
  let M := etaleAdditiveGroupSheaf X
  let d : M.obj ⟶ M.obj := (etaleArtinSchreier X p (artinSchreier_baseChar p c)).hom
  have hd : constantPrimeToAdditivePresheaf p c ≫ d = 0 := by
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro z
    change (rootScalarSections (V.unop.hom ≫ c) z) ^ p -
      rootScalarSections (V.unop.hom ≫ c) z = 0
    rw [← map_pow, ZMod.pow_card, sub_self]
  have hfac : toSheafify X.smallEtaleTopology P ≫
      (constantPrimeToAdditive p c).hom = constantPrimeToAdditivePresheaf p c :=
    constantPrimeToAdditive_fac p c
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ M.property
  change toSheafify X.smallEtaleTopology P ≫
      ((constantPrimeToAdditive p c).hom ≫ d) = toSheafify X.smallEtaleTopology P ≫ 0
  exact (Category.assoc (toSheafify X.smallEtaleTopology P)
    (constantPrimeToAdditive p c).hom d).symm.trans
      ((congrArg (fun t : P ⟶ M.obj => t ≫ d) hfac).trans
        (hd.trans (comp_zero (f := toSheafify X.smallEtaleTopology P) (Z := M.obj)).symm))

/-- The structural constant map factors through the actual Artin--Schreier kernel. -/
def constantPrimeToArtinSchreierKernel (c : X ⟶ Spec (.of (ZMod p))) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of (ZMod p)) ⟶
        kernel (etaleArtinSchreier X p (artinSchreier_baseChar p c)) :=
  kernel.lift (etaleArtinSchreier X p (artinSchreier_baseChar p c))
    (constantPrimeToAdditive p c) (constantPrimeToAdditive_artinSchreier p c)

/-- Original constant generators presented in the original kernel. -/
def constantPrimeKernelPresentation (c : X ⟶ Spec (.of (ZMod p))) :
    (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p)) ⟶
      (kernel (etaleArtinSchreier X p (artinSchreier_baseChar p c))).obj :=
  toSheafify X.smallEtaleTopology _ ≫ (constantPrimeToArtinSchreierKernel p c).hom

/-- The kernel presentation retains the original scalar sections. -/
theorem constantPrimeKernelPresentation_ι (c : X ⟶ Spec (.of (ZMod p))) :
    constantPrimeKernelPresentation p c ≫
      (kernel.ι (etaleArtinSchreier X p (artinSchreier_baseChar p c))).hom =
        constantPrimeToAdditivePresheaf p c := by
  let P := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p))
  let C := (constantSheaf X.smallEtaleTopology AddCommGrpCat).obj
    (AddCommGrpCat.of (ZMod p))
  let η : P ⟶ C.obj := toSheafify X.smallEtaleTopology P
  let k := kernel.ι (etaleArtinSchreier X p (artinSchreier_baseChar p c))
  have h : (constantPrimeToArtinSchreierKernel p c).hom ≫ k.hom =
      (constantPrimeToAdditive p c).hom :=
    congrArg (fun t : C ⟶ etaleAdditiveGroupSheaf X => t.hom)
      (kernel.lift_ι (etaleArtinSchreier X p (artinSchreier_baseChar p c))
        (constantPrimeToAdditive p c) (constantPrimeToAdditive_artinSchreier p c))
  change (η ≫ (constantPrimeToArtinSchreierKernel p c).hom) ≫ k.hom = _
  exact (Category.assoc η (constantPrimeToArtinSchreierKernel p c).hom k.hom).trans
    ((congrArg (fun t : C.obj ⟶ (etaleAdditiveGroupSheaf X).obj => η ≫ t) h).trans
      (constantPrimeToAdditive_fac p c))

/-- Every Frobenius-fixed element of an ordinary local F_p-algebra is constant. -/
theorem local_artinSchreier_root_is_constant
    (R : Type) [CommRing R] [IsLocalRing R] (ι : ZMod p →+* R)
    (a : R) (ha : a ^ p - a = 0) : ∃ z : ZMod p, a = ι z := by
  have : CharP R p := charP_of_injective_ringHom ι.injective p
  let ρ := (IsLocalRing.residue R).comp ι
  have : CharP (IsLocalRing.ResidueField R) p := charP_of_injective_ringHom ρ.injective p
  have hrespow : (IsLocalRing.residue R a) ^ p = IsLocalRing.residue R a := by
    rw [← map_pow, sub_eq_zero.mp ha]
  obtain ⟨z, hz⟩ := ArtinSchreierTheory.exists_zmod_of_pow_eq p
    (IsLocalRing.ResidueField R) hrespow
  have hres : IsLocalRing.residue R a = IsLocalRing.residue R (ι z) :=
    hz.symm.trans (congrArg (fun f : ZMod p →+* IsLocalRing.ResidueField R => f z)
      (Subsingleton.elim (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField R)) ρ))
  refine ⟨z, ?_⟩
  have hdiff : ¬ IsUnit (a - ι z) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, hres, sub_self]
    exact not_not_intro rfl
  have haroot : (artinSchreierPolynomial p (0 : R)).eval a = 0 := by
    simp only [artinSchreierPolynomial, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, ha, sub_zero]
  have hzroot : (artinSchreierPolynomial p (0 : R)).eval (ι z) = 0 := by
    simp only [artinSchreierPolynomial, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← map_pow, ZMod.pow_card, sub_self, sub_zero]
  have hder : IsUnit (((artinSchreierPolynomial p (0 : R)).derivative).eval a) := by
    rw [artinSchreierPolynomial_derivative, Polynomial.eval_neg, Polynomial.eval_one]
    exact isUnit_neg_one
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub haroot hzroot hdiff hder

open AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange in
/-- Actual Frobenius-fixed sections are locally original prime-field constants. -/
theorem artinSchreier_root_is_locally_constant
    (c : X ⟶ Spec (.of (ZMod p))) (a : Γ(X, ⊤)) (ha : a ^ p - a = 0) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ z : ZMod p,
      U.ι.appTop.hom a = rootScalarSections (U.ι ≫ c) z := by
  let g := (X.presheaf.germ ⊤ x trivial).hom
  let ι := g.comp (rootScalarSections c)
  obtain ⟨z, hz⟩ := local_artinSchreier_root_is_constant p (X.presheaf.stalk x) ι
    (g a) (by rw [← map_pow, ← map_sub, ha, map_zero])
  obtain ⟨W, hxW, i, j, heq⟩ := X.presheaf.germ_eq (U := ⊤) (V := ⊤) x
    trivial trivial a (rootScalarSections c z) hz
  let U : X.Opens := W
  have hij : i = j := Subsingleton.elim _ _
  rw [hij] at heq
  refine ⟨U, hxW, z, ?_⟩
  rw [artinSchreier_scalar_comp]
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective
  change ((U.ι.appTop ≫ U.topIso.hom) a) =
    (U.ι.appTop ≫ U.topIso.hom) (rootScalarSections c z)
  rw [opens_ι_appTop_topIso_hom]
  have hj : j = homOfLE (le_top : U ≤ ⊤) := Subsingleton.elim _ _
  rw [hj] at heq
  exact heq

/-- Constants are locally distinguished by their images in the original kernel. -/
theorem constantPrimeKernelPresentation_locallyInjective
    (c : X ⟶ Spec (.of (ZMod p))) :
    Presheaf.IsLocallyInjective X.smallEtaleTopology (constantPrimeKernelPresentation p c) := by
  constructor
  intro V a b hab
  let S := Presheaf.equalizerSieve
    (F := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p))) a b
  change S ∈ X.smallGrothendieckTopology
    (show MorphismProperty Scheme from @Etale) V.unop
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (le_refl _)]
  apply (Scheme.mem_toGrothendieck_smallPretopology
    (P := show MorphismProperty Scheme from @Etale)
    (Q := show MorphismProperty Scheme from @Etale) V.unop S).mpr
  intro x
  have hu : (constantPrimeToAdditivePresheaf p c).app V a =
      (constantPrimeToAdditivePresheaf p c).app V b := by
    have h := congrArg (fun t =>
      (kernel.ι (etaleArtinSchreier X p (artinSchreier_baseChar p c))).hom.app V t) hab
    have hι := congrArg (fun t => t.app V) (constantPrimeKernelPresentation_ι p c)
    exact (ConcreteCategory.congr_hom hι a).symm.trans
      (h.trans (ConcreteCategory.congr_hom hι b))
  have heq : a = b := by
    let g := (V.unop.left.presheaf.germ ⊤ x trivial).hom
    apply (g.comp (rootScalarSections (V.unop.hom ≫ c))).injective
    exact congrArg (fun t : Γ(V.unop.left, ⊤) => g t) hu
  exact ⟨V.unop, 𝟙 V.unop, x, heq, inferInstance, rfl⟩

/-- Every actual kernel section is locally an original constant. -/
theorem constantPrimeKernelPresentation_locallySurjective
    (c : X ⟶ Spec (.of (ZMod p))) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (constantPrimeKernelPresentation p c) := by
  constructor
  intro V s
  let k := kernel.ι (etaleArtinSchreier X p (artinSchreier_baseChar p c))
  let a : Γ(V.left, ⊤) := k.hom.app (op V) s
  have ha : a ^ p - a = 0 := by
    have hz := ConcreteCategory.congr_hom
      (congrArg (fun f => f.hom.app (op V))
        (kernel.condition (etaleArtinSchreier X p (artinSchreier_baseChar p c)))) s
    exact hz
  let S := Presheaf.imageSieve (constantPrimeKernelPresentation p c) s
  change S ∈ X.smallGrothendieckTopology
    (show MorphismProperty Scheme from @Etale) V
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (le_refl _)]
  apply (Scheme.mem_toGrothendieck_smallPretopology
    (P := show MorphismProperty Scheme from @Etale)
    (Q := show MorphismProperty Scheme from @Etale) V S).mpr
  intro x
  obtain ⟨U, hxU, z, hz⟩ := artinSchreier_root_is_locally_constant p (V.hom ≫ c) a ha x
  let W : X.Etale := Scheme.Etale.mk (U.ι ≫ V.hom)
  let g : W ⟶ V := MorphismProperty.Over.homMk U.ι rfl
  refine ⟨W, g, ⟨x, hxU⟩, ?_, inferInstance, rfl⟩
  refine ⟨z, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective (k.hom.app (op W))).mp inferInstance
  have hι : k.hom.app (op W) ((constantPrimeKernelPresentation p c).app (op W) z) =
      (constantPrimeToAdditivePresheaf p c).app (op W) z :=
    ConcreteCategory.congr_hom
      (congrArg (fun t :
        (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p)) ⟶
          (etaleAdditiveGroupSheaf X).obj => t.app (op W))
            (constantPrimeKernelPresentation_ι p c)) z
  have hk := ConcreteCategory.congr_hom (k.hom.naturality g.op) s
  refine hι.trans ?_
  refine Eq.trans ?_ hk.symm
  change rootScalarSections ((U.ι ≫ V.hom) ≫ c) z = U.ι.appTop.hom a
  rw [Category.assoc]
  exact hz.symm

/-- The actual constant Z/p sheaf is the kernel of the original Frobenius difference. -/
def constantPrimeArtinSchreierKernelIso (c : X ⟶ Spec (.of (ZMod p))) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of (ZMod p)) ≅
        kernel (etaleArtinSchreier X p (artinSchreier_baseChar p c)) := by
  have : Presheaf.IsLocallyInjective X.smallEtaleTopology
      (constantPrimeKernelPresentation p c) := constantPrimeKernelPresentation_locallyInjective p c
  have : Presheaf.IsLocallySurjective X.smallEtaleTopology
      (constantPrimeKernelPresentation p c) := constantPrimeKernelPresentation_locallySurjective p c
  have hW := X.smallEtaleTopology.W_of_isLocallyBijective (constantPrimeKernelPresentation p c)
  have hMap : X.smallEtaleTopology.W (constantPrimeToArtinSchreierKernel p c).hom :=
    (X.smallEtaleTopology.W.precomp_iff _ _
      (X.smallEtaleTopology.W_toSheafify
        ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ZMod p))))).mp hW
  have : IsIso (constantPrimeToArtinSchreierKernel p c) :=
    (X.smallEtaleTopology.W_sheafToPresheaf_map_iff_isIso _).mp hMap
  exact asIso (constantPrimeToArtinSchreierKernel p c)

end EtaleCohomology
