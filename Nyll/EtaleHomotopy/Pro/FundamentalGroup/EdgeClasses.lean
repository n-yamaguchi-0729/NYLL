/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeClassification

/-!
# Pointed gauge classes

Pointed gauge equivalence is stable under pullback and change of group.
On a connected pointed simplicial set the resulting quotient is naturally
identified with homomorphisms out of the fundamental group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {H : Type s} [Group H] {X Y : SSet.{u}}
  {c d b : EdgeCocycle G X} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- The identity change of frame. -/
theorem Gauge.refl (c : EdgeCocycle G X) (x : X _⦋0⦌) : c.Gauge c x :=
  ⟨fun _ ↦ 1, rfl, fun _ ↦ (mul_one _).trans (one_mul _).symm⟩

/-- Invert a pointed change of frame. -/
theorem Gauge.symm (h : c.Gauge d x) : d.Gauge c x := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun z ↦ (a z)⁻¹, by simp only [ha, inv_one], fun e ↦ ?_⟩
  apply mul_left_cancel (a := a (X.δ 0 e))
  rw [← mul_assoc, ← he, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Compose pointed changes of frame. -/
theorem Gauge.trans (h : c.Gauge d x) (k : d.Gauge b x) : c.Gauge b x := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨p, hp, hf⟩ := k
  refine ⟨fun z ↦ p z * a z, by simp only [hp, ha, mul_one], fun e ↦ ?_⟩
  rw [← mul_assoc, hf, mul_assoc, he, mul_assoc]

/-- A pointed simplicial map pulls back pointed changes of frame. -/
theorem Gauge.pullback (h : c.Gauge d x) (f : Y ⟶ X) (hf : f.app _ y = x) :
    (c.pullback f).Gauge (d.pullback f) y := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun z ↦ a (f.app _ z), (congrArg a hf).trans ha, fun e ↦ ?_⟩
  simp only [SSet.δ_naturality_apply]
  exact he _

/-- The equivalence relation of pointed gauge transformations. -/
def gaugeSetoid (G : Type v) [Group G] (x : X _⦋0⦌) : Setoid (EdgeCocycle G X) where
  r c d := c.Gauge d x
  iseqv := ⟨fun c ↦ Gauge.refl c x, fun h ↦ Gauge.symm h, fun h k ↦ Gauge.trans h k⟩

/-- Pointed gauge classes of edge cocycles. -/
abbrev Classes (G : Type v) [Group G] (x : X _⦋0⦌) := Quotient (gaugeSetoid G x)

/-- The class represented by a cocycle. -/
def toClass (c : EdgeCocycle G X) (x : X _⦋0⦌) : Classes G x :=
  Quotient.mk (gaugeSetoid G x) c

/-- A pullback on pointed gauge classes. -/
def pullbackClass (f : Y ⟶ X) (hf : f.app _ y = x) : Classes G x → Classes G y :=
  Quotient.map (fun c ↦ c.pullback f) (fun _ _ h ↦ Gauge.pullback h f hf)

/-- Change the structure group of a cocycle. -/
def map (c : EdgeCocycle G X) (φ : G →* H) : EdgeCocycle H X where
  c e := φ (c.c e)
  cocycle t := by rw [c.cocycle, map_mul]

/-- A change of structure group sends gauges to gauges. -/
theorem Gauge.map (h : c.Gauge d x) (φ : G →* H) : (c.map φ).Gauge (d.map φ) x := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun z ↦ φ (a z), by simp only [ha, map_one], fun e ↦ ?_⟩
  exact (map_mul φ _ _).symm.trans ((congrArg φ (he e)).trans (map_mul φ _ _))

/-- Change the structure group of a pointed gauge class. -/
def mapClass (φ : G →* H) : Classes G x → Classes H x :=
  Quotient.map (fun c ↦ c.map φ) (fun _ _ h ↦ Gauge.map h φ)

/-- Changing the structure group acts by postcomposition. -/
theorem representation_map (c : EdgeCocycle G X) (x : X _⦋0⦌) (φ : G →* H) :
    (c.map φ).representation x = φ.comp (c.representation x) := by
  have h : (c.map φ).monodromy = c.monodromy ⋙ SingleObj.mapHom _ _ φ := by
    refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) ?_
    intro y z e
    erw [eqToHom_refl, Category.id_comp, Category.comp_id, monodromy_homMk,
      Functor.comp_map, monodromy_homMk]
    rfl
  refine MonoidHom.ext fun γ ↦ ?_
  rw [representation_apply, h]
  rfl

variable [X.IsPreconnected]

/-- Pointed edge cocycles up to gauge equivalence classify based representations. -/
def classesEquiv (G : Type v) [Group G] (x : X _⦋0⦌) :
    Classes G x ≃ (fundamentalGroup x →* G) :=
  Equiv.ofBijective (Quotient.lift (fun c : EdgeCocycle G X ↦ c.representation x)
    (fun c d h ↦ c.representation_eq d x h)) (by
      constructor
      · intro a b
        obtain ⟨c, rfl⟩ := Quotient.exists_rep a
        obtain ⟨d, rfl⟩ := Quotient.exists_rep b
        exact fun h ↦ Quotient.sound ((c.representation_eq_iff d x).mp h)
      · intro ρ
        obtain ⟨c, hc⟩ := representation_surjective x ρ
        exact ⟨c.toClass x, hc⟩)

/-- Evaluation on representatives computes the classification. -/
@[simp]
theorem classesEquiv_toClass (c : EdgeCocycle G X) (x : X _⦋0⦌) :
    classesEquiv G x (c.toClass x) = c.representation x := rfl

/-- The classification is natural in the coefficient group. -/
theorem classesEquiv_mapClass (φ : G →* H) (a : Classes G x) :
    classesEquiv H x (mapClass φ a) = φ.comp (classesEquiv G x a) := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  exact c.representation_map x φ

/-- The classification is contravariantly natural in the pointed simplicial set. -/
theorem classesEquiv_pullbackClass [Y.IsPreconnected] (f : Y ⟶ X) (hf : f.app _ y = x)
    (a : Classes G x) :
    classesEquiv G y (pullbackClass f hf a) =
      (classesEquiv G x a).comp (mapFundamentalGroup f hf) := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  exact c.representation_pullback f hf

end EtaleHomotopy.EdgeCocycle
