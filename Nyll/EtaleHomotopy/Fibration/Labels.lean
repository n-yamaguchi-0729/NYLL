/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Copies
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Locally constant labels on schemes

A map to a disjoint union of copies is a map to the common scheme
together with a locally constant label. We use the clopen fibers
of the label as a coproduct decomposition, so this works on arbitrary
test schemes, including non-noetherian ones.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

/-- Labels on a scheme with values in a discrete set. -/
abbrev Labels (S : Scheme.{u}) (B : Type u) := LocallyConstant S B

namespace Labels

variable {S T U V : Scheme.{u}} {B : Type u}

/-- Restrict a label along a scheme morphism. -/
def pull (f : T ⟶ S) (b : Labels S B) : Labels T B :=
  LocallyConstant.comap ⟨f, f.continuous⟩ b

@[simp]
theorem pull_apply (f : T ⟶ S) (b : Labels S B) (t : T) : pull f b t = b (f t) := rfl

@[simp]
theorem pull_id (b : Labels S B) : pull (𝟙 S) b = b := rfl

theorem pull_comp (g : U ⟶ T) (f : T ⟶ S) (b : Labels S B) :
    pull (g ≫ f) b = pull g (pull f b) := rfl

@[simp]
theorem pull_one [One B] (f : T ⟶ S) : pull f (1 : Labels S B) = 1 := rfl

@[simp]
theorem pull_mul [Mul B] (f : T ⟶ S) (a b : Labels S B) :
    pull f (a * b) = pull f a * pull f b := rfl

@[simp]
theorem pull_inv [Inv B] (f : T ⟶ S) (a : Labels S B) : pull f a⁻¹ = (pull f a)⁻¹ := rfl

theorem pull_injective (f : T ⟶ S) [Surjective f] : Function.Injective (pull (B := B) f) := by
  intro a b h
  ext x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact congrArg (fun z : Labels T B => z y) h

variable (a : Labels S B)

/-- The clopen piece with fixed label. -/
def part (b : B) : S.Opens := ⟨_, a.isLocallyConstant.isOpen_fiber b⟩

/-- The decomposition by fibers of a locally constant label. -/
def partition : IsColimit (Cofan.mk S (fun b => (part a b).ι)) := by
  refine (nonempty_isColimit_cofanMk_of _ ?_ ?_).some
  · simp only [Scheme.Opens.opensRange_ι]
    apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a x, rfl⟩
  · intro b c h
    change Disjoint (part a b).ι.opensRange (part a c).ι.opensRange
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    apply TopologicalSpace.Opens.coe_disjoint.mp
    exact Set.disjoint_left.mpr fun x hx hy => h ((show a x = b from hx).symm.trans hy)

theorem hom_ext {f g : S ⟶ T} (h : ∀ b, (part a b).ι ≫ f = (part a b).ι ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (partition a) f g h

theorem pull_part (b : B) : pull (part a b).ι a = LocallyConstant.const _ b :=
  LocallyConstant.ext fun x => x.property

/-- Apply a family of maps, selecting the map by the label. -/
def piecewise (f : B → (S ⟶ T)) : S ⟶ T :=
  Cofan.IsColimit.desc (partition a) (fun b => (part a b).ι ≫ f b)

@[reassoc]
theorem part_piecewise (f : B → (S ⟶ T)) (b : B) :
    (part a b).ι ≫ piecewise a f = (part a b).ι ≫ f b :=
  Cofan.IsColimit.fac (partition a) _ b

theorem comp_piecewise_of_const (f : B → (S ⟶ T)) (g : U ⟶ S) (b : B)
    (h : pull g a = LocallyConstant.const U b) : g ≫ piecewise a f = g ≫ f b := by
  have hr : Set.range g ⊆ Set.range (part a b).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun z : Labels U B => z x) h
  let i := IsOpenImmersion.lift (part a b).ι g hr
  have hi : i ≫ (part a b).ι = g := IsOpenImmersion.lift_fac _ _ _
  rw [← hi, Category.assoc, part_piecewise, Category.assoc]

theorem comp_piecewise (f : B → (S ⟶ T)) (g : U ⟶ S) :
    g ≫ piecewise a f = piecewise (pull g a) (fun b => g ≫ f b) := by
  apply hom_ext (pull g a)
  intro b
  rw [part_piecewise, ← Category.assoc, ← Category.assoc]
  exact comp_piecewise_of_const a f _ _ (pull_part (pull g a) b)

theorem piecewise_const (f : B → (S ⟶ T)) (b : B) :
    piecewise (LocallyConstant.const _ b) f = f b := by
  have h := comp_piecewise_of_const (LocallyConstant.const S b) f (𝟙 S) b rfl
  rwa [Category.id_comp, Category.id_comp] at h

theorem piecewise_comp (f : B → (S ⟶ T)) (g : T ⟶ U) :
    piecewise a f ≫ g = piecewise a (fun b => f b ≫ g) := by
  apply hom_ext a
  intro b
  rw [part_piecewise_assoc, part_piecewise]

end Labels

namespace Copies

open Labels

variable {S T U : Scheme.{u}} {B : Type u}

/-- Reading the summand label gives a locally constant function. -/
def label (S : Scheme.{u}) (B : Type u) : Labels (Copies S B) B where
  toFun z := ((sigmaMk (fun _ : B => S)).symm z).1
  isLocallyConstant := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro b
    convert (isClopen_range_sigmaι (fun _ : B => S) b).isOpen using 1
    ext z
    obtain ⟨⟨c, x⟩, rfl⟩ := (sigmaMk (fun _ : B => S)).surjective z
    change ((sigmaMk (fun _ : B => S)).symm _).1 = b ↔ _
    rw [Homeomorph.symm_apply_apply, sigmaMk_mk]
    constructor
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨y, h⟩
      exact congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp h.symm)

@[simp]
theorem label_ι (s : S) (b : B) : label S B (ι S b s) = b := by
  change ((sigmaMk (fun _ : B => S)).symm _).1 = b
  rw [ι, ← sigmaMk_mk, Homeomorph.symm_apply_apply]

/-- Map into the summand determined by a locally constant label. -/
def into (f : T ⟶ S) (b : Labels T B) : T ⟶ Copies S B :=
  piecewise b (fun i => f ≫ ι S i)

@[reassoc (attr := simp)]
theorem into_fold (f : T ⟶ S) (b : Labels T B) : into f b ≫ fold S B = f := by
  apply Labels.hom_ext b
  intro i
  rw [into, part_piecewise_assoc, Category.assoc, ι_fold, Category.comp_id]

theorem comp_into (g : U ⟶ T) (f : T ⟶ S) (b : Labels T B) :
    g ≫ into f b = into (g ≫ f) (pull g b) := by
  rw [into, into, comp_piecewise]
  simp only [Category.assoc]

theorem into_const (f : T ⟶ S) (b : B) :
    into f (LocallyConstant.const _ b) = f ≫ ι S b :=
  piecewise_const _ b

theorem pull_label_into (f : T ⟶ S) (b : Labels T B) : pull (into f b) (label S B) = b := by
  ext t
  let i := (part b (b t)).ι
  let z : (part b (b t) : Scheme.{u}) := ⟨t, rfl⟩
  have h : i ≫ into f b = i ≫ f ≫ ι S (b t) := part_piecewise _ _ _
  change label S B ((i ≫ into f b) z) = b t
  rw [h, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, label_ι]

theorem into_fold_label (f : T ⟶ Copies S B) :
    into (f ≫ fold S B) (pull f (label S B)) = f := by
  suffices h : into (fold S B) (label S B) = 𝟙 _ by
    rw [← comp_into, h, Category.comp_id]
  apply Copies.hom_ext
  intro b
  have h : pull (ι S b) (label S B) = LocallyConstant.const _ b :=
    LocallyConstant.ext fun x => label_ι x b
  rw [comp_into, h, into_const, ι_fold, Category.id_comp, Category.comp_id]

theorem into_ext {f g : T ⟶ Copies S B} (h : f ≫ fold S B = g ≫ fold S B)
    (k : pull f (label S B) = pull g (label S B)) : f = g := by
  exact (into_fold_label f).symm.trans (by rw [h, k, into_fold_label])

end Copies

end EtaleHomotopy
