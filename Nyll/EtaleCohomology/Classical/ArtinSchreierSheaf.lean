/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.MultiplicativeGroup
public import Nyll.EtaleCohomology.Classical.KummerSequence
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineArtinSchreierCover
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The actual additive etale sheaf and Artin--Schreier root covers

The global-section presheaf is already represented by the affine line and its fppf descent
is available. We reuse that proof to construct the additive sheaf on the small etale site.
The existing Artin--Schreier root algebra, pulled back along the original map to global
sections, makes Frobenius minus the identity locally surjective on every scheme, including
proper schemes. Its kernel sequence is therefore short exact.

The hypothesis that p is zero, rather than an exact-characteristic instance on every etale
object, retains empty objects. Identifying the kernel with constant Z/p and comparing
additive-sheaf cohomology with coherent cohomology are subsequent steps.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology

/-- The actual additive global-sections presheaf satisfies fppf descent,
using the existing affine-line representation. -/
theorem isSheaf_fppf_additive_globalSections :
    Presheaf.IsSheaf Scheme.fppfTopology.{u}
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact FppfRepresentableGroupSchemeSheaf.presieve_isSheaf_fppf_gammaForget

/-- The additive sheaf has the original global sections as its sections. -/
def etaleAdditiveGroupSheaf (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (restrictBigEtaleAbelianSheaf X).obj
    ⟨Scheme.Γ ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat,
      Presheaf.IsSheaf.of_le (by
        apply Scheme.grothendieckTopology_monotone
        intro U V f hf
        have : Etale f := hf
        exact ⟨inferInstance, inferInstance⟩)
        isSheaf_fppf_additive_globalSections⟩

/-- The additive comparison is literal, so the original ring maps are retained. -/
def etaleAdditiveGroupSectionsEquiv (X : Scheme.{u}) (V : X.Etale) :
    (etaleAdditiveGroupSheaf X).obj.obj (op V) ≃+ Γ(V.left, ⊤) :=
  AddEquiv.refl _

/-- Vanishing of a natural scalar is retained on every etale object. -/
theorem natCast_eq_zero_etale_sections (X : Scheme.{u}) (p : ℕ)
    (hp : (p : Γ(X, ⊤)) = 0) (V : X.Etale) : (p : Γ(V.left, ⊤)) = 0 := by
  rw [← map_natCast V.hom.appTop.hom p, hp, map_zero]

/-- Frobenius minus the identity as an additive map, also on the zero ring. -/
def artinSchreierAddHom (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) : R →+ R where
  toFun a := a ^ p - a
  map_zero' := by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
  map_add' a b := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) a b
    rw [hr, hp, zero_mul, zero_mul, zero_mul, add_zero]
    abel

/-- The actual small-etale Frobenius-difference morphism. -/
def etaleArtinSchreier (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) :
    etaleAdditiveGroupSheaf X ⟶ etaleAdditiveGroupSheaf X where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom
        (artinSchreierAddHom Γ(V.unop.left, ⊤) p
          (natCast_eq_zero_etale_sections X p hp V.unop))
      naturality := by
        intro V W g
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro a
        let s : Γ(V.unop.left, ⊤) := a
        change (g.unop.left.appTop.hom s) ^ p - g.unop.left.appTop.hom s =
          g.unop.left.appTop.hom (s ^ p - s)
        rw [map_sub, map_pow] }

/-- The sheaf morphism is the actual polynomial on original sections. -/
theorem etaleArtinSchreier_apply (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (V : X.Etale)
    (a : (etaleAdditiveGroupSheaf X).obj.obj (op V)) :
    etaleAdditiveGroupSectionsEquiv X V ((etaleArtinSchreier X p hp).hom.app (op V) a) =
      (etaleAdditiveGroupSectionsEquiv X V a) ^ p -
        etaleAdditiveGroupSectionsEquiv X V a := rfl

/-- Every global additive section on the original scheme acquires an
Artin--Schreier root on an actual finite etale surjective cover. -/
theorem exists_finiteEtale_artinSchreier_root (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (a : Γ(X, ⊤)) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsFiniteEtale f ∧ Function.Surjective f ∧
      ∃ b : Γ(Y, ⊤), b ^ p - b = f.appTop.hom a := by
  classical
  by_cases hR : Nontrivial Γ(X, ⊤)
  · have : Nontrivial Γ(X, ⊤) := hR
    have : CharP Γ(X, ⊤) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
    let R : CommRingCat.{u} := Γ(X, ⊤)
    let A : CommRingCat.{u} := .of (ArtinSchreierAlgebra R p a)
    let φ : R ⟶ A := CommRingCat.ofHom (algebraMap R A)
    let q : Spec A ⟶ Spec R := Spec.map φ
    have : IsFiniteEtale q := artinSchreierAlgebra_isFiniteEtale R p a
    have : Module.FaithfullyFlat R A := artinSchreierAlgebra_faithfullyFlat R p a
    have : Surjective q := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
    let Y : Scheme.{u} := pullback q X.toSpecΓ
    let f : Y ⟶ X := pullback.snd q X.toSpecΓ
    let ψ : A ⟶ Γ(Y, ⊤) :=
      (Scheme.ΓSpecIso A).inv ≫ (pullback.fst q X.toSpecΓ).appTop
    have hψ : φ ≫ ψ = f.appTop := by
      dsimp only [ψ, f, q]
      rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop,
        pullback.condition, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
        Iso.inv_hom_id_assoc]
    let b : Γ(Y, ⊤) := ψ (AdjoinRoot.root
      (ValuationTheory.DiscreteValuationField.artinSchreierPolynomial p a))
    refine ⟨Y, f, inferInstance, f.surjective, b, ?_⟩
    change (ψ.hom _) ^ p - ψ.hom _ = _
    rw [← map_pow, ← map_sub, artinSchreierAlgebra_root]
    exact congrArg (fun k : R ⟶ Γ(Y, ⊤) => k a) hψ
  · have : Subsingleton Γ(X, ⊤) := not_nontrivial_iff_subsingleton.mp hR
    exact ⟨X, 𝟙 X, ⟨⟩, Function.surjective_id, 0, Subsingleton.elim _ _⟩

/-- The native root construction lifts sections on each actual etale object. -/
theorem exists_finiteEtale_artinSchreier_lift (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (V : X.Etale)
    (s : (etaleAdditiveGroupSheaf X).obj.obj (op V)) :
    ∃ (W : X.Etale) (g : W ⟶ V), IsFiniteEtale g.left ∧ Function.Surjective g.left ∧
      ∃ t : (etaleAdditiveGroupSheaf X).obj.obj (op W),
        (etaleArtinSchreier X p hp).hom.app (op W) t =
          (etaleAdditiveGroupSheaf X).obj.map g.op s := by
  obtain ⟨Y, f, hf, hs, b, hb⟩ := exists_finiteEtale_artinSchreier_root V.left p
    (natCast_eq_zero_etale_sections X p hp V) (etaleAdditiveGroupSectionsEquiv X V s)
  have : Etale f := hf.toEtale
  let W : X.Etale := Scheme.Etale.mk (f ≫ V.hom)
  let g : W ⟶ V := MorphismProperty.Over.homMk
    (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤) f rfl
  refine ⟨W, g, hf, hs, (etaleAdditiveGroupSectionsEquiv X W).symm b, ?_⟩
  exact hb

/-- Frobenius minus the identity is locally surjective by the original root covers. -/
theorem etaleArtinSchreier_isLocallySurjective (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (etaleArtinSchreier X p hp).hom := by
  constructor
  intro V s
  obtain ⟨W, g, _, hs, t, ht⟩ := exists_finiteEtale_artinSchreier_lift X p hp V s
  let S : Sieve V := Presheaf.imageSieve (etaleArtinSchreier X p hp).hom s
  have hg : S g := ⟨t, ht⟩
  have hS : S ∈ (X.smallPretopology
      (P := show MorphismProperty Scheme.{u} from @Etale)
      (Q := show MorphismProperty Scheme.{u} from @Etale)).toGrothendieck V := by
    apply (Scheme.mem_toGrothendieck_smallPretopology
      (P := show MorphismProperty Scheme.{u} from @Etale)
      (Q := show MorphismProperty Scheme.{u} from @Etale) V S).mpr
    intro x
    obtain ⟨y, hy⟩ := hs x
    exact ⟨W, g, y, hg, inferInstance, hy⟩
  rw [← Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
    X (le_refl _)] at hS
  exact hS

/-- The actual Artin--Schreier morphism is an epimorphism on the small etale site. -/
theorem etaleArtinSchreier_epi (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) : Epi (etaleArtinSchreier X p hp) := by
  have : Presheaf.IsLocallySurjective X.smallEtaleTopology
      (etaleArtinSchreier X p hp).hom := etaleArtinSchreier_isLocallySurjective X p hp
  infer_instance

/-- The kernel sequence of the original Frobenius difference. -/
abbrev etaleArtinSchreierComplex (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (kernel.ι (etaleArtinSchreier X p hp))
    (etaleArtinSchreier X p hp) (kernel.condition _)

/-- The original Artin--Schreier kernel sequence is short exact on every scheme. -/
theorem etaleArtinSchreierComplex_shortExact (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) : (etaleArtinSchreierComplex X p hp).ShortExact := by
  have : Epi (etaleArtinSchreier X p hp) := etaleArtinSchreier_epi X p hp
  exact { exact := ShortComplex.exact_kernel (etaleArtinSchreier X p hp) }

end EtaleCohomology
