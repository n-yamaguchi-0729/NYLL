/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.FiniteTwoLayerDescent
public import Nyll.JannsenWingberg.Lifting.WildLiftImage

/-! # Wild image and surjectivity of lower central lifts -/

public section

namespace JannsenWingberg.LowerQCentral

variable {H G : Type*} [Group H] [TopologicalSpace H] [Finite H]
  [Group G] [TopologicalSpace G]

/-- Any higher lift of a surjective finite quotient map with full wild image again has full
wild image and is surjective, once the known stage is beyond the first wild term. -/
theorem surjective_and_wildImage_of_ambient_lift {p Q i j : ℕ} [Fact p.Prime]
    (W : Subgroup H) [W.Normal] (hW : IsPGroup p W) (hpQ : p ∣ Q)
    (hi : 1 ≤ i) (hij : i ≤ j) (P : Subgroup G)
    (f : G →ₜ* H ⧸ ambientTerm W Q i) (g : G →ₜ* H ⧸ ambientTerm W Q j)
    (hf : Function.Surjective f) (hLift : (ambientTransition W Q hij).comp g = f)
    (hPf : P.map f.toMonoidHom = W.map (QuotientGroup.mk' (ambientTerm W Q i))) :
    Function.Surjective g ∧
      P.map g.toMonoidHom = W.map (QuotientGroup.mk' (ambientTerm W Q j)) := by
  let S := ambientTerm W Q
  let π (k : ℕ) := QuotientGroup.mk' (S k)
  let t := ambientTransition W Q hij
  have hπ {a b : H} (h : π i a = π i b) : a / b ∈ S i :=
    (QuotientGroup.eq_iff_div_mem (N := S i)).mp h
  have hWmem {a b : H} (hb : b ∈ W) (hab : π i a = π i b) : a ∈ W := by
    have hd : a / b ∈ W := Subgroup.map_subtype_le _ (hπ hab)
    simpa only [div_mul_cancel] using W.mul_mem hd hb
  have hAt (z : G) {a : H} (ha : π j a = g z) : π i a = f z :=
    (congrArg t ha).trans (DFunLike.congr_fun hLift z)
  have hInto : P.map g.toMonoidHom ≤ W.map (π j) := by
    rintro _ ⟨z, hz, rfl⟩
    have hm : f z ∈ W.map (π i) := hPf ▸ ⟨z, hz, rfl⟩
    obtain ⟨b, hb, hbz⟩ := hm
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (S j) (g z)
    exact ⟨a, hWmem hb ((hAt z ha).trans hbz.symm), ha⟩
  let V : Subgroup W := (P.map g.toMonoidHom).comap ((π j).comp W.subtype)
  have hOnto : Function.Surjective ((QuotientGroup.mk' (term Q i)).comp V.subtype) := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (term Q i) q
    have hm : π i (b : H) ∈ P.map f.toMonoidHom := hPf.symm ▸ ⟨b, b.property, rfl⟩
    obtain ⟨z, hz, hzb⟩ := hm
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (S j) (g z)
    have hab := (hAt z ha).trans hzb
    let c : W := ⟨a, hWmem b.property hab⟩
    have hc : c ∈ V := ⟨z, hz, ha.symm⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    apply (QuotientGroup.eq_iff_div_mem (N := term Q i)).2
    obtain ⟨w, hw, hwb⟩ := hπ hab
    exact (Subtype.ext hwb : w = c / b) ▸ hw
  have hV : Function.Surjective V.subtype :=
    surjective_of_surjective_mod_term hW hpQ hi V.subtype hOnto
  have hWild : P.map g.toMonoidHom = W.map (π j) := by
    apply le_antisymm hInto
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨a', h'⟩ := hV (⟨a, ha⟩ : W)
    have hValue := congrArg (fun b : W => π j (b : H)) h'
    exact hValue ▸ (show π j (a'.val : H) ∈ P.map g.toMonoidHom from a'.property)
  refine ⟨?_, hWild⟩
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (S j) x
  obtain ⟨z, hza⟩ := hf (π i a)
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (S j) (g z)
  have hdiff : a / b ∈ W := Subgroup.map_subtype_le _ (hπ (hza.symm.trans (hAt z hb).symm))
  have hm : π j (a / b) ∈ P.map g.toMonoidHom := hWild.symm ▸ ⟨a / b, hdiff, rfl⟩
  obtain ⟨z', _, hz'⟩ := hm
  refine ⟨z' * z, ?_⟩
  change g (z' * z) = π j a
  rw [map_mul, show g z' = π j (a / b) from hz', ← hb, ← map_mul, div_mul_cancel]

end JannsenWingberg.LowerQCentral
