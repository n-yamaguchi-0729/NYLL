/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Sections.SectionRing
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerSectionProduct
public import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
public import Mathlib.Algebra.DirectSum.Ring

/-! # The graded algebra of sections of an invertible sheaf

A frame determines a multiplicative coordinate on homogeneous elements.
These coordinates detect equality at any common degree. This suffices to
construct the graded ring directly, before forming the direct sum.
-/

@[expose] public section

noncomputable section

universe u

open Opposite CategoryTheory MonoidalCategory DirectSum AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.GradedOAlgebra

namespace SectionRingConstruction

variable {S : Type u} [CommRing S] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)

scoped instance (n : ℕ) : Module Γ(X, ⊤) (Sec f L n) :=
  inferInstanceAs (Module Γ(X, ⊤) Γ(L.tensorPow n, ⊤))

private structure Chart where
  U : X.Opens
  s : Γ(L, U)
  basis : IsFrameOn s U

private def chartEquiv (c : Chart L) (n : ℕ) :
    Γ(X, c.U) ≃ₗ[Γ(X, c.U)] Γ(L.tensorPow n, c.U) :=
  (c.basis.tensorPowSection n).parametrization le_rfl le_rfl

private def read (c : Chart L) {n : ℕ} (x : Sec f L n) : Γ(X, c.U) :=
  (chartEquiv L c n).symm ((L.tensorPow n).presheaf.map (homOfLE (le_top : c.U ≤ ⊤)).op x)

private theorem read_eq (c : Chart L) {n : ℕ} (x : Sec f L n) :
    read f L c x • tensorPowSection (L.presheaf.map (homOfLE (le_refl c.U)).op c.s) n =
      (L.tensorPow n).presheaf.map (homOfLE (le_top : c.U ≤ ⊤)).op x := by
  rw [← map_tensorPowSection]
  exact (chartEquiv L c n).apply_symm_apply _

private theorem read_product (c : Chart L) {m n : ℕ} (x : Sec f L m) (y : Sec f L n) :
    read f L c (mulSec f L x y) = read f L c x * read f L c y := by
  apply (chartEquiv L c (m + n)).injective
  let i := (homOfLE (le_top : c.U ≤ ⊤)).op
  let μ := (tensorPowAdd L m n).hom
  refine ((chartEquiv L c (m + n)).apply_symm_apply _).trans ?_
  refine (PresheafOfModules.naturality_apply μ.val i
    (tensorSections (L := L.tensorPow m) (M := L.tensorPow n) (U := ⊤) x y)).symm.trans ?_
  change μ.app c.U ((L.tensorPow m ⊗ L.tensorPow n).presheaf.map i
    (tensorSections (L := L.tensorPow m) (M := L.tensorPow n) (U := ⊤) x y)) =
    (read f L c x * read f L c y) •
      (L.tensorPow (m + n)).presheaf.map (homOfLE (le_refl c.U)).op (tensorPowSection c.s _)
  unfold i μ
  erw [map_homOfLE_tensorSections, ← read_eq f L c x, ← read_eq f L c y,
    tensorSections_smul_left, tensorSections_smul_right, Hom.app_smul, Hom.app_smul,
    smul_smul, tensorPowAdd_hom_app_tensorSections_tensorPowSection, map_tensorPowSection]

/-- The global unit in degree zero. -/
def identitySection : Sec f L 0 := unitSection (X := X) ⊤

private theorem read_identity (c : Chart L) : read f L c (identitySection f L) = 1 := by
  apply (chartEquiv L c 0).injective
  refine ((chartEquiv L c 0).apply_symm_apply _).trans ?_
  change (𝟙_ X.Modules).presheaf.map (homOfLE (le_top : c.U ≤ ⊤)).op (unitSection ⊤) =
    (1 : Γ(X, c.U)) • (𝟙_ X.Modules).presheaf.map (homOfLE (le_refl c.U)).op (unitSection c.U)
  rw [one_smul, map_unitSection, map_unitSection]

variable [Fact (Scheme.Modules.IsInvertible L)]

private theorem same_degree {m n : ℕ} {x : Sec f L m} {y : Sec f L n} (e : m = n)
    (h : ∀ c, read f L c x = read f L c y) :
    (Sigma.mk m x : Σ k, Sec f L k) = ⟨n, y⟩ := by
  subst n
  apply congrArg (Sigma.mk (β := fun k => (Sec f L k : Type u)) m)
  have cover : (⊤ : X.Opens) ≤ ⨆ c : Chart L, c.U := by
    intro z _
    obtain ⟨U, s, hz, hs⟩ := (Fact.out : Scheme.Modules.IsInvertible L).exists_isFrameOn z
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, s, hs⟩, hz⟩
  apply (sectionsOnCoverEquiv (L.tensorPow m) (fun c : Chart L => c.U) ⊤ (fun _ => le_top)
    cover).injective
  exact Subtype.ext (funext fun c => (chartEquiv L c m).symm.injective (h c))

/-- Multiplication of global tensor powers as a bilinear map. -/
def pair (m n : ℕ) :
    Γ(L.tensorPow m, ⊤) →ₗ[Γ(X, ⊤)] Γ(L.tensorPow n, ⊤) →ₗ[Γ(X, ⊤)]
      Γ(L.tensorPow (m + n), ⊤) :=
  (tensorSectionsBilin (L.tensorPow m) (L.tensorPow n) ⊤).compr₂
    ((tensorPowAdd L m n).hom.val.app (op ⊤)).hom

/-- The identities only require scalar arithmetic after reading in a frame. -/
scoped instance gradedSections : DirectSum.GCommRing (fun n => (Sec f L n : Type u)) where
  mul := fun {_ _} x y => mulSec f L x y
  one := identitySection f L
  gnpow_zero' := @GradedMonoid.GMonoid.gnpowRec_zero ℕ (fun n => (Sec f L n : Type u)) _
    ⟨fun x y => mulSec f L x y⟩
    ⟨identitySection f L⟩
  gnpow_succ' := @GradedMonoid.GMonoid.gnpowRec_succ ℕ (fun n => (Sec f L n : Type u)) _
    ⟨fun x y => mulSec f L x y⟩
    ⟨identitySection f L⟩
  mul_zero := fun {m n} x => map_zero (pair L m n x)
  zero_mul := fun {m n} y => map_zero ((pair L m n).flip y)
  mul_add := fun {m n} x y z => map_add (pair L m n x) y z
  add_mul := fun {m n} x y z => map_add ((pair L m n).flip z) x y
  one_mul := by
    rintro ⟨n, x⟩
    refine same_degree f L (x := mulSec f L (identitySection f L) x) (y := x) (zero_add n) ?_
    intro c
    rw [read_product, read_identity, one_mul]
  mul_one := by
    rintro ⟨n, x⟩
    refine same_degree f L (x := mulSec f L x (identitySection f L)) (y := x) (add_zero n) ?_
    intro c
    rw [read_product, read_identity, mul_one]
  mul_assoc := by
    rintro ⟨m, x⟩ ⟨n, y⟩ ⟨k, z⟩
    refine same_degree f L (x := mulSec f L (mulSec f L x y) z)
      (y := mulSec f L x (mulSec f L y z)) (add_assoc m n k) ?_
    intro c
    simp only [read_product, mul_assoc]
  mul_comm := by
    rintro ⟨m, x⟩ ⟨n, y⟩
    refine same_degree f L (x := mulSec f L x y) (y := mulSec f L y x) (add_comm m n) ?_
    intro c
    rw [read_product, read_product, mul_comm]
  natCast n := n • identitySection f L
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ _
  intCast z := z • identitySection f L
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

theorem smul_mul' (s : S) (a b : ⨁ n, Sec f L n) : s • a * b = s • (a * b) := by
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, zero_mul, smul_zero]
  | add a a' ha ha' => rw [smul_add, add_mul, ha, ha', add_mul, smul_add]
  | of m x =>
    induction b using DirectSum.induction_on with
    | zero => rw [mul_zero, mul_zero, smul_zero]
    | add b b' hb hb' => rw [mul_add, hb, hb', mul_add, smul_add]
    | of n y =>
      rw [← DirectSum.of_smul, DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (fun d => (Sec f L d : Type u)) (m + n))
        (show mulSec f L (s • x) y = s • mulSec f L x y from
          map_smul ((pair L m n).flip y) (baseScalar f s) x)

theorem mul_smul' (s : S) (a b : ⨁ n, Sec f L n) : a * s • b = s • (a * b) := by
  rw [mul_comm, smul_mul' f L, mul_comm b a]

scoped instance instAlgebra : Algebra S (⨁ n, Sec f L n) :=
  Algebra.ofModule (smul_mul' f L) (mul_smul' f L)

/-- Homogeneous pieces as images of linear injections. -/
def 𝓡 (n : ℕ) : Submodule S (⨁ n, Sec f L n) :=
  LinearMap.range (DirectSum.lof S ℕ (fun k => (Sec f L k : Type u)) n)

/-- Identify sections with their image in the graded ring. -/
def pieceEquiv (n : ℕ) : Sec f L n ≃ₗ[S] 𝓡 f L n :=
  LinearEquiv.ofInjective (DirectSum.lof S ℕ (fun k => (Sec f L k : Type u)) n)
    (fun x y h => by
      have eq := congrArg (fun r : ⨁ k, Sec f L k => r n) h
      simpa only [DirectSum.lof_apply] using eq)

/-- Additive inclusion into the homogeneous piece. -/
def toPiece (n : ℕ) : Sec f L n →+ 𝓡 f L n := (pieceEquiv f L n).toLinearMap.toAddMonoidHom

/-- Map a finite sum of sections to its homogeneous components. -/
def decomposeHom : (⨁ n, Sec f L n) →+ ⨁ n, 𝓡 f L n :=
  DirectSum.map (toPiece f L)

scoped instance : DirectSum.Decomposition (𝓡 f L) := by
  refine DirectSum.Decomposition.ofAddHom _ (decomposeHom f L) ?_ ?_
  · apply DirectSum.addHom_ext
    intro n x
    rw [AddMonoidHom.comp_apply, decomposeHom, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  · apply DirectSum.addHom_ext
    intro n y
    obtain ⟨x, rfl⟩ := (pieceEquiv f L n).surjective y
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    change DirectSum.map (toPiece f L) (DirectSum.of _ n x) = DirectSum.of _ n (toPiece f L n x)
    exact DirectSum.map_of _ _ _

private theorem prod {m n : ℕ} (x : Sec f L m) (y : Sec f L n) :
    (pieceEquiv f L m x).val * (pieceEquiv f L n y).val =
      (pieceEquiv f L (m + n) (mulSec f L x y)).val :=
  DirectSum.of_mul_of (A := fun k => (Sec f L k : Type u)) x y

scoped instance instGradedAlgebra : GradedAlgebra (𝓡 f L) where
  one_mem := (pieceEquiv f L 0 (identitySection f L)).property
  mul_mem := by
    intro m n x y hx hy
    obtain ⟨a, ha⟩ := (pieceEquiv f L m).surjective ⟨x, hx⟩
    obtain ⟨b, hb⟩ := (pieceEquiv f L n).surjective ⟨y, hy⟩
    rw [← show (pieceEquiv f L m a).val = x from congrArg Subtype.val ha,
      ← show (pieceEquiv f L n b).val = y from congrArg Subtype.val hb, prod]
    exact Subtype.property _

private def ι (n : ℕ) (x : 𝓡 f L n) : Γ(L.tensorPow n, ⊤) := (pieceEquiv f L n).symm x

private theorem isSectionRing : IsSectionRing f L (⨁ n, Sec f L n) (𝓡 f L) (ι f L) where
  realization n := ⟨(pieceEquiv f L n).symm, fun _ => rfl⟩
  map_one := (pieceEquiv f L 0).symm_apply_apply (identitySection f L)
  map_mul m n x y := by
    apply (pieceEquiv f L (m + n)).injective
    unfold ι
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [← prod, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end SectionRingConstruction

open scoped DirectSum SectionRingConstruction in
/-- The graded algebra of tensor powers exists over the given base. -/
theorem exists_isSectionRing
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra S R) (𝓡 : ℕ → Submodule S R) (_ : GradedAlgebra 𝓡)
        (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)),
      AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι := by
  have : Fact (Scheme.Modules.IsInvertible L) := ⟨hL⟩
  exact ⟨⨁ n, SectionRingConstruction.Sec f L n, inferInstance, inferInstance,
    SectionRingConstruction.𝓡 f L, inferInstance, _, SectionRingConstruction.isSectionRing f L⟩

end AlgebraicGeometry.GradedOAlgebra
