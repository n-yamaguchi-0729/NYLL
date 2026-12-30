/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Cover
public import Nyll.EtaleHomotopy.Tensor.Matching
public import Nyll.EtaleHomotopy.Hypercover.Rigid

/-!
# Disjoint unions of rigid diagrams

The marking on each matching cover is obtained by remembering the
label in addition to the original lift. This is compatible with arbitrary
maps of the label sets and with gluing maps defined on each copy.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {B C : Type u}
  {I : ℕ → Prop} [Downward I]
  (U : RigidDiagram P X I)

theorem ι_comparison (n : ℕ) (hn : I n) (b : B) :
    Copies.ι (U.obj n hn) b ≫ (U.toEtaleDiagram.copies B).comparison n hn =
      U.comparison n hn ≫ Copies.ι (U.prior n hn).matching b ≫
        ((U.prior n hn).copiesMatchingIso B).hom := by
  rw [EtaleDiagram.ι_copiesMatchingIso_hom]
  exact (U.toEtaleDiagram.inclusion b).comparison_naturality n hn

/-- Copy a rigid diagram over a set of labels. -/
def copies (B : Type u) : RigidDiagram P (Copies X B) I where
  toEtaleDiagram := U.toEtaleDiagram.copies B
  cover n hn := (U.cover n hn).copies ((U.prior n hn).copiesMatchingIso B)
    (U.ι_comparison n hn)

/-- Inclusion of an individual copy as a rigid map. -/
def inclusion (b : B) : U.Hom (U.copies B) (Copies.ι X b) where
  toHom := U.toEtaleDiagram.inclusion b
  preserves n hn := (U.cover n hn).preserves_ι ((U.prior n hn).copiesMatchingIso B)
    (U.ι_comparison n hn) b

theorem preserves_copies {V Z : Scheme.{u}} {p : V ⟶ Z} (a : RigidCover P p)
    (n : ℕ) (hn : I n) (g : Copies (U.obj n hn) B ⟶ V)
    (h : ∀ b, (U.cover n hn).Preserves a (Copies.ι _ b ≫ g)) :
    ((U.copies B).cover n hn).Preserves a g :=
  (U.cover n hn).preserves_desc ((U.prior n hn).copiesMatchingIso B)
    (U.ι_comparison n hn) a g h

variable {U} {V : RigidDiagram P Y I}

/-- Preservation of chosen points by degeneracies survives disjoint unions. -/
theorem Pointed.copies (h : U.Pointed) (B : Type u) : (U.copies B).Pointed := by
  intro m n a _ hm hn
  refine U.preserves_copies _ n hn (Copies.repeatMap B (U.map a hm hn)) fun b => ?_
  rw [Copies.repeatMap, Copies.ι_map]
  exact RigidCover.Preserves.comp (h a hm hn) ((U.inclusion b).preserves m hm)

/-- Apply a rigid map and a change of labels. -/
def Hom.copies {f : X ⟶ Y} (φ : U.Hom V f) (g : B → C) :
    (U.copies B).Hom (V.copies C) (Copies.map f g) where
  app n hn := Copies.map (φ.app n hn) g
  w n hn := by
    change Copies.map _ _ ≫ Copies.map (V.π n hn) _ = Copies.map (U.π n hn) _ ≫ _
    rw [← Copies.map_comp, ← Copies.map_comp, φ.w]
    rfl
  naturality a hm hn := by
    change Copies.map (U.map a hm hn) _ ≫ Copies.map _ _ = _ ≫ Copies.map (V.map a hm hn) _
    rw [← Copies.map_comp, ← Copies.map_comp, φ.naturality]
    rfl
  preserves n hn := by
    refine U.preserves_copies _ n hn (Copies.map (φ.app n hn) g) fun b => ?_
    rw [Copies.ι_map]
    exact RigidCover.Preserves.comp (φ.preserves n hn) ((V.inclusion (g b)).preserves n hn)

end RigidDiagram

end EtaleHomotopy
