/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerCoordinates
import Mathlib.RingTheory.Henselian

/-!
# Local description of Kummer coordinates

Over a domain with a full set of roots of invertible order, étale
locally every root is one of the chosen roots. It suffices to work in
the ordinary local rings. The roots are distinct in the residue field,
and equality there lifts uniquely since the derivative is a unit.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology.KummerCoordinates

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}} {n : ℕ}
  [NeZero n] {A : AddCommGrpCat.{u}}

private theorem root_in_local_ring
    (B : Type u) [CommRing B] [IsLocalRing B] (ι : R →+* B)
    (hn : IsUnit (n : R)) (hc : Nat.card (rootsOfUnity n R) = n)
    (a : Bˣ) (ha : a ^ n = 1) :
    ∃ ζ : rootsOfUnity n R, (a : B) = ι ((ζ : Rˣ) : R) := by
  let ρ := (IsLocalRing.residue B).comp ι
  let b : rootsOfUnity n (IsLocalRing.ResidueField B) :=
    ⟨Units.map (IsLocalRing.residue B).toMonoidHom a, by
      apply (mem_rootsOfUnity n _).mpr
      rw [← map_pow, ha, map_one]⟩
  obtain ⟨ζ, hζ⟩ := (restrictRootsOfUnity_bijective_of_card ρ hn hc).surjective b
  refine ⟨ζ, ?_⟩
  have hres : IsLocalRing.residue B (a : B) =
      IsLocalRing.residue B (ι ((ζ : Rˣ) : R)) :=
    (congrArg (fun z : rootsOfUnity n (IsLocalRing.ResidueField B) =>
      ((z : (IsLocalRing.ResidueField B)ˣ) : IsLocalRing.ResidueField B)) hζ).symm
  have hdiff : ¬ IsUnit ((a : B) - ι ((ζ : Rˣ) : R)) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, hres, sub_self]
    exact not_not_intro rfl
  let P : Polynomial B := Polynomial.X ^ n - 1
  have ha' : P.eval (a : B) = 0 := by
    rw [show P = Polynomial.X ^ n - 1 from rfl, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, ← Units.val_pow_eq_pow_val, ha,
      Units.val_one, sub_self]
  have hζ' : P.eval (ι ((ζ : Rˣ) : R)) = 0 := by
    rw [show P = Polynomial.X ^ n - 1 from rfl, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, ← map_pow,
      (mem_rootsOfUnity' n _).mp ζ.property, map_one, sub_self]
  have hder : IsUnit (P.derivative.eval (a : B)) := by
    simpa only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_natCast, map_natCast] using
      (hn.map ι).mul (a.isUnit.pow (n - 1))
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ha' hζ' hdiff hder

open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange in
private theorem locally_scalar (c : X ⟶ Spec (.of R))
    (hn : IsUnit (n : R)) (hc : Nat.card (rootsOfUnity n R) = n)
    (a : (Γ(X, ⊤) : Type u)ˣ) (ha : a ^ n = 1) (x : X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ ζ : rootsOfUnity n R,
      Units.map U.ι.appTop.hom.toMonoidHom a =
        Units.map (scalar (U.ι ≫ c)).toMonoidHom (ζ : Rˣ) := by
  let g := (X.presheaf.germ ⊤ x trivial).hom
  obtain ⟨ζ, hζ⟩ := root_in_local_ring (X.presheaf.stalk x) (g.comp (scalar c)) hn hc
    (Units.map g.toMonoidHom a) (by rw [← map_pow, ha, map_one])
  obtain ⟨W, hxW, i, j, heq⟩ :=
    X.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial
      (a : Γ(X, ⊤)) (scalar c ((ζ : Rˣ) : R)) hζ
  let U : X.Opens := W
  rw [show i = j from Subsingleton.elim _ _] at heq
  refine ⟨U, hxW, ζ, ?_⟩
  apply Units.ext
  rw [scalar_comp]
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective
  change ((U.ι.appTop ≫ U.topIso.hom) (a : Γ(X, ⊤))) =
    (U.ι.appTop ≫ U.topIso.hom) (scalar c ((ζ : Rˣ) : R))
  rw [opens_ι_appTop_topIso_hom]
  rw [show j = homOfLE (le_top : U ≤ ⊤) from Subsingleton.elim _ _] at heq
  exact heq

variable (c : X ⟶ Spec (.of R)) (χ : A ≃+ Additive (rootsOfUnity n R))

private noncomputable abbrev presentation :=
  toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A) ≫ (map c χ).hom

omit [NeZero n] in
private theorem locallyInjective (hn : IsUnit (n : R)) :
    Presheaf.IsLocallyInjective X.smallEtaleTopology (presentation c χ) := by
  constructor
  intro V a b hab
  let S := Presheaf.equalizerSieve (F := (Functor.const X.Etaleᵒᵖ).obj A) a b
  change S ∈ X.smallGrothendieckTopology
    (show MorphismProperty Scheme.{u} from @Etale) V.unop
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (le_refl _)]
  apply (Scheme.mem_toGrothendieck_smallPretopology
    (P := show MorphismProperty Scheme.{u} from @Etale)
    (Q := show MorphismProperty Scheme.{u} from @Etale) V.unop S).mpr
  intro x
  refine ⟨V.unop, 𝟙 V.unop, x, ?_, inferInstance, rfl⟩
  have h : value (map c χ) V.unop a = value (map c χ) V.unop b :=
    congrArg ((kernel.ι (etaleMultiplicativeGroupPower X n)).hom.app V) hab
  rw [value_map, value_map] at h
  change a = b
  apply χ.injective
  apply Additive.toMul.injective
  let g := (V.unop.left.presheaf.germ ⊤ x trivial).hom
  apply restrictRootsOfUnity_injective_of_isUnit (g.comp (scalar (V.unop.hom ≫ c))) hn
  apply rootsOfUnity.coe_injective
  exact congrArg (fun t : Additive ((Γ(V.unop.left, ⊤) : Type u)ˣ) =>
    g ((t.toMul : (Γ(V.unop.left, ⊤) : Type u)ˣ) : Γ(V.unop.left, ⊤))) h

private theorem locallySurjective (hn : IsUnit (n : R)) (hc : Nat.card (rootsOfUnity n R) = n) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (presentation c χ) := by
  constructor
  intro V s
  let k := kernel.ι (etaleMultiplicativeGroupPower X n)
  let a : (Γ(V.left, ⊤) : Type u)ˣ := (k.hom.app (op V) s).toMul
  have ha : a ^ n = 1 := by
    have hz := ConcreteCategory.congr_hom
      (congrArg (fun f => f.hom.app (op V))
        (kernel.condition (etaleMultiplicativeGroupPower X n))) s
    change (etaleMultiplicativeGroupPower X n).hom.app (op V)
      (k.hom.app (op V) s) = 0 at hz
    exact congrArg Additive.toMul hz
  let S := Presheaf.imageSieve (presentation c χ) s
  change S ∈ X.smallGrothendieckTopology (show MorphismProperty Scheme.{u} from @Etale) V
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (le_refl _)]
  apply (Scheme.mem_toGrothendieck_smallPretopology
    (P := show MorphismProperty Scheme.{u} from @Etale)
    (Q := show MorphismProperty Scheme.{u} from @Etale) V S).mpr
  intro x
  obtain ⟨U, hxU, ζ, hζ⟩ := locally_scalar (V.hom ≫ c) hn hc a ha x
  let W : X.Etale := Scheme.Etale.mk (U.ι ≫ V.hom)
  let g : W ⟶ V := MorphismProperty.Over.homMk U.ι rfl
  refine ⟨W, g, ⟨x, hxU⟩, ⟨χ.symm (Additive.ofMul ζ), ?_⟩, inferInstance, rfl⟩
  apply (AddCommGrpCat.mono_iff_injective (k.hom.app (op W))).mp inferInstance
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (k.hom.naturality g.op) s).symm
  change value (map c χ) W (χ.symm (Additive.ofMul ζ)) = _
  rw [value_map, χ.apply_symm_apply]
  apply Additive.toMul.injective
  change Units.map (scalar ((U.ι ≫ V.hom) ≫ c)).toMonoidHom
    (ζ : Rˣ) = Units.map U.ι.appTop.hom.toMonoidHom a
  rw [Category.assoc]
  exact hζ.symm

/-- The chosen coordinates yield an isomorphism with the Kummer kernel
if their order is a unit and the group has the full cardinality. -/
theorem isIso_map (hn : IsUnit (n : R)) (hc : Nat.card (rootsOfUnity n R) = n) :
    IsIso (map c χ) := by
  have := locallyInjective c χ hn
  have := locallySurjective c χ hn hc
  have hw := X.smallEtaleTopology.W_of_isLocallyBijective (presentation c χ)
  have h : X.smallEtaleTopology.W (map c χ).hom :=
    (X.smallEtaleTopology.W.precomp_iff _ _ (X.smallEtaleTopology.W_toSheafify
      ((Functor.const X.Etaleᵒᵖ).obj A))).mp hw
  exact (X.smallEtaleTopology.W_sheafToPresheaf_map_iff_isIso _).mp h

end EtaleCohomology.KummerCoordinates
