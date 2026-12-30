/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Galois.Topology

/-!
# Density from the orbits of individual points
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

open scoped PreGaloisCategory

universe u v w

namespace FiberAction

variable {C : Type w} [Category.{v} C] [HasFiniteLimits C]
    (F : C ⥤ FintypeCat.{u}) [PreservesFiniteLimits F]

private theorem pair {X Y : C} (x : F.obj X) (y : F.obj Y) :
    ∃ z : F.obj (X ⨯ Y), F.map prod.fst z = x ∧ F.map prod.snd z = y := by
  let T := F ⋙ FintypeCat.incl
  let : PreservesFiniteLimits T := comp_preservesFiniteLimits F FintypeCat.incl
  let e := PreservesLimitPair.iso T X Y ≪≫ Types.binaryProductIso (T.obj X) (T.obj Y)
  refine ⟨e.inv (x, y), ?_, ?_⟩
  · change ((Types.binaryProductIso _ _).inv ≫ (PreservesLimitPair.iso T X Y).inv ≫
      T.map prod.fst) (x, y) = x
    rw [PreservesLimitPair.iso_inv_fst, Types.binaryProductIso_inv_comp_fst]
    rfl
  · change ((Types.binaryProductIso _ _).inv ≫ (PreservesLimitPair.iso T X Y).inv ≫
      T.map prod.snd) (x, y) = y
    rw [PreservesLimitPair.iso_inv_snd, Types.binaryProductIso_inv_comp_snd]
    rfl

private theorem terminalPoint : Nonempty (F.obj (⊤_ C)) := by
  let T := F ⋙ FintypeCat.incl
  let : PreservesFiniteLimits T := comp_preservesFiniteLimits F FintypeCat.incl
  let e := (Types.isTerminalEquivUnique (T.obj (⊤_ C)))
    (IsTerminal.isTerminalObj T (⊤_ C) terminalIsTerminal)
  exact ⟨e.default⟩

private theorem simultaneous {ι : Type*} (I : Finset ι) (A : ι → C) (x : ∀ i, F.obj (A i)) :
    ∃ (X : C) (z : F.obj X), ∀ i ∈ I, ∃ p : X ⟶ A i, F.map p z = x i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨z⟩ := terminalPoint F
    exact ⟨_, z, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i I _ ih =>
    obtain ⟨X, z, h⟩ := ih
    obtain ⟨y, hl, hr⟩ := pair F (x i) z
    refine ⟨_, y, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨prod.fst, hl⟩
    obtain ⟨p, hp⟩ := h j hj
    refine ⟨prod.snd ≫ p, ?_⟩
    rw [F.map_comp, FintypeCat.comp_apply, hr, hp]

/-- If every fiber element has the same orbit under a family of
automorphisms as under all of them, the family is dense. Injectivity,
connectedness and the existence of Galois closures are unnecessary. -/
theorem denseRange {G : Type*} (m : G → Aut F)
    (horbit : ∀ (σ : Aut F) (X : C) (x : F.obj X),
      ∃ g, (m g).asIso.hom.app X x = σ.asIso.hom.app X x) :
    DenseRange m := by
  classical
  intro σ
  apply mem_closure_iff.mpr
  intro U hU hσ
  obtain ⟨V, ho, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, W, hW, h⟩ := isOpen_pi_iff.mp ho (autEmbedding F σ) hσ
  let J := Σ i : I, F.obj i.val
  let : Fintype J := Fintype.ofFinite _
  let A : J → C := fun j => j.1.val
  obtain ⟨X, z, hz⟩ := simultaneous F (Finset.univ : Finset J) A (fun j => j.2)
  obtain ⟨g, hg⟩ := horbit σ X z
  refine ⟨m g, h ?_, ⟨g, rfl⟩⟩
  intro Y hY
  suffices e : autEmbedding F (m g) Y = autEmbedding F σ Y by
    rw [e]
    exact (hW Y hY).2
  apply Aut.ext
  apply Iso.ext
  apply FintypeCat.hom_ext
  intro y
  obtain ⟨p, hp⟩ := hz ⟨⟨Y, hY⟩, y⟩ (Finset.mem_univ _)
  have hp' : F.map p z = y := hp
  change (m g).asIso.hom.app Y y = σ.asIso.hom.app Y y
  rw [← hp', NatTrans.naturality_apply, NatTrans.naturality_apply, hg]

end FiberAction

end Nyll.ModuliOfCurves.Comparison
