/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Equivalence

/-!
# Basepoint transport in the cell lifting criterion

Collar transport preserves the constant class and is natural in
continuous maps. These two properties suffice to propagate the kernel
and image hypotheses along any path of basepoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Higher.Collar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X} {y y' : Y} (N : Type) [Fintype N] [Nonempty N] [DecidableEq N]

/-- The identity class goes to the identity class along a path. -/
theorem transport_one (r : Path x x') : transport r N 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
  symm
  exact Quotient.sound (along_of_homotopy (N := N) r (p := GenLoop.const)
    (q := GenLoop.const)
    ⟨⟨fun z ↦ r z.1, r.continuous.comp continuous_fst⟩, fun _ ↦ r.source, fun _ ↦ r.target⟩
    (fun _ _ _ ↦ rfl))

/-- Naturality of basepoint transport, allowing non-definitional
equalities at either endpoint. -/
theorem transport_map (r : Path x x') (f : C(X, Y)) (h : f x = y) (h' : f x' = y')
    (s : Path y y') (hs : ∀ t, s t = f (r t)) (p : HomotopyGroup N X x) :
    transport s N (Higher.map N f h p) = Higher.map N f h' (transport r N p) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep p
  refine congrArg Quotient.mk'' (GenLoop.ext (along s (mapLoop f h p))
    (mapLoop f h' (along r p)) fun z ↦ ?_)
  change paste s (mapLoop f h p) 1 z = f (paste r p 1 z)
  unfold paste
  split
  · rfl
  · exact hs _

end EtaleHomotopy.Higher.Collar

namespace EtaleHomotopy.CellLift

open Higher.Collar

variable {A B C D E F : TopCat.{u}} (N : Type) [Finite N] [Nonempty N] [DecidableEq N]

/-- Carry the kernel hypothesis along a path in the source. -/
theorem kernel_along (u : A ⟶ B) (α : A ⟶ C) {x y : A} (r : Path x y)
    (h : (Higher.map N u.hom (x := x) rfl).ker ≤ (Higher.map N α.hom (x := x) rfl).ker) :
    (Higher.map N u.hom (x := y) rfl).ker ≤ (Higher.map N α.hom (x := y) rfl).ker := by
  let := Fintype.ofFinite N
  intro q hq
  obtain ⟨p, rfl⟩ := (transport r N).surjective q
  have hp : Higher.map N u.hom (x := x) rfl p = 1 := by
    apply (transport (r.map u.hom.continuous) N).injective
    rw [transport_map N r u.hom rfl rfl _ (fun _ ↦ rfl), transport_one]
    exact hq
  have h' : Higher.map N α.hom (x := x) rfl p = 1 := h hp
  change Higher.map N α.hom (x := y) rfl (transport r N p) = 1
  rw [← transport_map N r α.hom rfl rfl (r.map α.hom.continuous) (fun _ ↦ rfl),
    h', transport_one]

/-- Carry the image hypothesis along a path in the middle space. -/
theorem image_along (v : C ⟶ D) (w : E ⟶ F) (γ : C ⟶ E) (δ : D ⟶ F)
    (hv : v ≫ δ = γ ≫ w) {x y : C} (r : Path x y)
    (im : ∀ p : HomotopyGroup N D (v x), ∃ q : HomotopyGroup N E (γ x),
      Higher.map _ δ.hom (ConcreteCategory.congr_hom hv x) p = Higher.map _ w.hom rfl q)
    (p : HomotopyGroup N D (v y)) :
    ∃ q : HomotopyGroup N E (γ y),
      Higher.map _ δ.hom (ConcreteCategory.congr_hom hv y) p = Higher.map _ w.hom rfl q := by
  let := Fintype.ofFinite N
  let s := r.map v.hom.continuous
  let t := r.map γ.hom.continuous
  let a := t.map w.hom.continuous
  obtain ⟨p, rfl⟩ := (transport s N).surjective p
  obtain ⟨q, hq⟩ := im p
  refine ⟨transport t N q, ?_⟩
  rw [← transport_map N s δ.hom (ConcreteCategory.congr_hom hv x)
      (ConcreteCategory.congr_hom hv y) a
      (fun z ↦ (ConcreteCategory.congr_hom hv (r z)).symm),
    ← transport_map N t w.hom rfl rfl a (fun _ ↦ rfl), hq]

end EtaleHomotopy.CellLift
