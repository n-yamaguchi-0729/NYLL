/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.SpecialBaseChange

/-!
# Fiber products of étale diagrams

We allow a morphism between different bases on the left and take a morphism
over the identity on the right. Thus a single construction includes products
over the base, change of base, and the pullbacks used for homotopies.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y Z : Scheme.{u}} {I : ℕ → Prop}
  {U : EtaleDiagram X I} {V W : EtaleDiagram Y I} {f : X ⟶ Y}
  (φ : U.Hom W f) (ψ : V.Hom W (𝟙 Y))

/-- The simplex operator on the pullback of diagrams. -/
def fiberOperator {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : I m) (hn : I n) :
    pullback (φ.app n hn) (ψ.app n hn) ⟶ pullback (φ.app m hm) (ψ.app m hm) :=
  pullback.lift (pullback.fst _ _ ≫ U.map a hm hn) (pullback.snd _ _ ≫ V.map a hm hn)
    (by rw [Category.assoc, Category.assoc, φ.naturality, ψ.naturality, pullback.condition_assoc])

/-- The diagram obtained by pulling back the second map along the first, term by term. -/
def fiberProduct : EtaleDiagram X I where
  obj n hn := pullback (φ.app n hn) (ψ.app n hn)
  π n hn := pullback.fst _ _ ≫ U.π n hn
  etale _ _ := inferInstance
  map a hm hn := fiberOperator φ ψ a hm hn
  map_π a hm hn := by
    rw [fiberOperator, pullback.lift_fst_assoc, Category.assoc, map_π]
  map_id n hn := by
    apply pullback.hom_ext
    · rw [fiberOperator, pullback.lift_fst, map_id, Category.comp_id, Category.id_comp]
    · rw [fiberOperator, pullback.lift_snd, map_id, Category.comp_id, Category.id_comp]
  map_comp a b hl hm hn := by
    apply pullback.hom_ext
    · rw [fiberOperator, pullback.lift_fst, U.map_comp a b hl hm hn, Category.assoc,
        fiberOperator, fiberOperator, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    · rw [fiberOperator, pullback.lift_snd, V.map_comp a b hl hm hn, Category.assoc,
        fiberOperator, fiberOperator, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]

/-- The projection over the identity of the source base. -/
def fiberFst : (fiberProduct φ ψ).Hom U (𝟙 X) where
  app n hn := pullback.fst (φ.app n hn) (ψ.app n hn)
  w _ _ := (Category.comp_id _).symm
  naturality _ _ _ := pullback.lift_fst _ _ _

/-- The projection over the given base map. -/
def fiberSnd : (fiberProduct φ ψ).Hom V f where
  app n hn := pullback.snd (φ.app n hn) (ψ.app n hn)
  w n hn := by
    change pullback.snd (φ.app n hn) (ψ.app n hn) ≫ V.π n hn =
      (pullback.fst (φ.app n hn) (ψ.app n hn) ≫ U.π n hn) ≫ f
    rw [Category.assoc, ← φ.w, pullback.condition_assoc, ψ.w, Category.comp_id]
  naturality _ _ _ := pullback.lift_snd _ _ _

/-- The projections form a pullback square in every degree. -/
theorem isPullback_fiber (n : ℕ) (hn : I n) :
    IsPullback ((fiberFst φ ψ).app n hn) ((fiberSnd φ ψ).app n hn)
      (φ.app n hn) (ψ.app n hn) := IsPullback.of_hasPullback _ _

/-- The first projection is special whenever the second input map is special. -/
theorem isSpecial_fiberFst [Downward I] (h : ψ.IsSpecial) : (fiberFst φ ψ).IsSpecial :=
  h.of_isPullback (isPullback_fiber φ ψ)

/-- Joint detection by the two projections. -/
theorem fiber_ext {S : Scheme.{u}} {n : ℕ} {hn : I n}
    {a b : S ⟶ (fiberProduct φ ψ).obj n hn}
    (h : a ≫ (fiberFst φ ψ).app n hn = b ≫ (fiberFst φ ψ).app n hn)
    (h' : a ≫ (fiberSnd φ ψ).app n hn = b ≫ (fiberSnd φ ψ).app n hn) : a = b :=
  (isPullback_fiber φ ψ n hn).hom_ext h h'

variable {T : EtaleDiagram Z I} {g : Z ⟶ X} {k : Z ⟶ Y}
  (a : T.Hom U g) (b : T.Hom V k)
  (e : ∀ n hn, a.app n hn ≫ φ.app n hn = b.app n hn ≫ ψ.app n hn)

/-- The universal morphism to a fiber product of diagrams. -/
def fiberLift : T.Hom (fiberProduct φ ψ) g where
  app n hn := (isPullback_fiber φ ψ n hn).lift _ _ (e n hn)
  w n hn := by
    change _ ≫ (fiberFst φ ψ).app n hn ≫ U.π n hn = _
    rw [IsPullback.lift_fst_assoc, a.w]
  naturality d hm hn := by
    apply fiber_ext φ ψ
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc,
        (fiberFst φ ψ).naturality,
        IsPullback.lift_fst_assoc, a.naturality]
    · rw [Category.assoc, IsPullback.lift_snd, Category.assoc,
        (fiberSnd φ ψ).naturality,
        IsPullback.lift_snd_assoc, b.naturality]

@[reassoc (attr := simp)]
theorem fiberLift_fst (n : ℕ) (hn : I n) :
    (fiberLift φ ψ a b e).app n hn ≫ (fiberFst φ ψ).app n hn = a.app n hn :=
  (isPullback_fiber φ ψ n hn).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fiberLift_snd (n : ℕ) (hn : I n) :
    (fiberLift φ ψ a b e).app n hn ≫ (fiberSnd φ ψ).app n hn = b.app n hn :=
  (isPullback_fiber φ ψ n hn).lift_snd _ _ _

end EtaleDiagram

namespace Hypercover

variable {X Y : Scheme.{u}} {U : Hypercover X} {V W : Hypercover Y} {f : X ⟶ Y}

/-- Pulling a special map back along an arbitrary map of hypercovers gives a hypercover. -/
def fiberProduct (φ : U.Hom W f) (ψ : V.Hom W (𝟙 Y)) (h : ψ.IsSpecial) : Hypercover X :=
  ofSpecial (V := U) (EtaleDiagram.isSpecial_fiberFst φ ψ h)

/-- The product of hypercovers of a scheme. -/
def product (U V : Hypercover X) : Hypercover X :=
  fiberProduct (U := U) (V := V) (W := const X) U.toBase V.toBase V.isSpecial_toBase

end Hypercover

end EtaleHomotopy
