/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.HornRetraction

/-!
# Geometric faces and their overlaps in a horn

The horn is covered by finitely many compact simplex charts. If a point
has two presentations in these charts, enumeration of the support of
its barycentric coordinates gives a common ordered subsimplex.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.GeometricHorn

variable {n : ℕ} {i : Fin (n + 2)}

/-- Indices for the faces present in the horn. -/
abbrev Face (i : Fin (n + 2)) := {j : Fin (n + 2) // j ≠ i}

/-- A barycentric coordinate vanishes precisely on the opposite face. -/
theorem mem_face_iff (j : Fin (n + 2)) (s : StdSimplex ℝ (Fin (n + 2))) :
    s ∈ Set.range (StdSimplex.map j.succAbove) ↔ s.weights j = 0 := by
  rw [StdSimplex.mem_range_map_iff, Fin.range_succAbove]
  constructor
  · exact fun h => h j (fun e => e rfl)
  · intro h k hk
    have e : k = j := not_not.mp hk
    exact e.symm ▸ h

/-- Include a present face in the horn. -/
def face (j : Face i) : C(StdSimplex ℝ (Fin (n + 1)), horn i) :=
  ⟨fun s => ⟨s.map j.val.succAbove, j.val, j.property,
    (mem_face_iff _ _).mp (Set.mem_range_self s)⟩,
    (StdSimplex.continuous_map ℝ j.val.succAbove).subtype_mk _⟩

/-- Every point of a geometric horn has a presentation in one of its faces. -/
theorem exists_face (z : horn i) :
    ∃ (j : Face i) (s : StdSimplex ℝ (Fin (n + 1))), face j s = z := by
  obtain ⟨j, hj, e⟩ := z.property
  obtain ⟨s, hs⟩ := (mem_face_iff j z.val).mpr e
  exact ⟨⟨j, hj⟩, s, Subtype.ext hs⟩

/-- Continuity is tested on the finite collection of compact faces. -/
theorem continuous_of_faces {Y : Type*} [TopologicalSpace Y] (g : horn i → Y)
    (h : ∀ j : Face i, Continuous (g ∘ face j)) : Continuous g := by
  rw [continuous_iff_isClosed]
  intro s hs
  have e : g ⁻¹' s = ⋃ j : Face i, face j '' ((g ∘ face j) ⁻¹' s) := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · intro hz
      obtain ⟨j, t, rfl⟩ := exists_face z
      exact Set.mem_iUnion.mpr ⟨j, t, hz, rfl⟩
    · intro hz
      obtain ⟨j, t, ht, rfl⟩ := Set.mem_iUnion.mp hz
      exact ht
  rw [e]
  refine isClosed_iUnion_of_finite fun j => ?_
  let : T2Space (StdSimplex ℝ (Fin (n + 2))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact ((hs.preimage (h j)).isCompact.image (face j).continuous).isClosed

/-- Factoring through the enumeration of the support gives a simplicial
parametrization of the original point within its face. -/
theorem factor_support {m : ℕ} (j : Fin (n + 2)) (s : StdSimplex ℝ (Fin (n + 1)))
    (e : Fin (m + 1) ↪o Fin (n + 2)) (t : StdSimplex ℝ (Fin (m + 1)))
    (he : Set.range e = (s.map j.succAbove).weights.support)
    (ht : t.map e = s.map j.succAbove) :
    ∃ a : Fin (m + 1) →o Fin (n + 1),
      j.succAboveOrderEmb.toOrderHom.comp a = e.toOrderHom ∧ t.map a = s := by
  have h : ∀ k, e.toOrderHom k ∈ Set.range j.succAboveOrderEmb := by
    intro k
    change e k ∈ Set.range j.succAbove
    rw [Fin.range_succAbove]
    intro hj
    have he' : e k ∈ (s.map j.succAbove).weights.support := by
      rw [← Finset.mem_coe, ← he]
      exact Set.mem_range_self k
    have hz := (mem_face_iff j _).mp (Set.mem_range_self s)
    exact (Finsupp.mem_support_iff.mp he') ((show e k = j from hj).symm ▸ hz)
  obtain ⟨a, ha⟩ := Prism.factor_orderHom _ _ h
  refine ⟨a, ha, ?_⟩
  have eq : (t.map a).map j.succAbove = s.map j.succAbove := by
    rw [StdSimplex.map_map]
    exact (congrArg (fun f : Fin (m + 1) →o Fin (n + 2) => t.map f) ha).trans ht
  rw [← StdSimplex.weights_inj, StdSimplex.weights_map, StdSimplex.weights_map] at eq
  exact StdSimplex.ext (Finsupp.mapDomain_injective j.succAboveOrderEmb.injective eq)

/-- Two presentations of a point in the horn agree on a common simplicial chart. -/
theorem exists_common_face {j k : Face i} {s t : StdSimplex ℝ (Fin (n + 1))}
    (h : face j s = face k t) :
    ∃ (m : ℕ) (a b : Fin (m + 1) →o Fin (n + 1)) (w : StdSimplex ℝ (Fin (m + 1))),
      j.val.succAboveOrderEmb.toOrderHom.comp a =
        k.val.succAboveOrderEmb.toOrderHom.comp b ∧ w.map a = s ∧ w.map b = t := by
  have hz : s.map j.val.succAbove = t.map k.val.succAbove := congrArg Subtype.val h
  obtain ⟨m, e, he⟩ := Prism.enumerate
    (Finset.coe_nonempty.mpr (s.map j.val.succAbove).support_weights_nonempty)
    (isChain_of_trichotomous _)
  obtain ⟨w, hw⟩ := Prism.lift_weights _ he
  obtain ⟨a, ha, hs⟩ := factor_support j.val s e w he hw
  rw [hz] at he hw
  obtain ⟨b, hb, ht⟩ := factor_support k.val t e w he hw
  exact ⟨m, a, b, w, ha.trans hb.symm, hs, ht⟩

end EtaleHomotopy.GeometricHorn
